// Copyright (c) 2026 OceanBase.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! A removable role owns independent objects. Indexes, row types and array
//! types follow their parent and never become separate DROP OWNED roots.

use super::*;
use catalog_storage::{ObjectLockKind, ObjectLockMode::AccessExclusive};
use std::collections::BTreeSet;

pub(crate) trait OwnedRecord: Record<Key = Oid> {
    fn owner(&self) -> Option<Oid>;

    fn owner_address(&self) -> ObjectAddress {
        ObjectAddress::whole(Self::DEF.oid, self.key())
    }

    fn owner_dependency(&self, db: Oid) -> Option<SharedDependency> {
        let owner = self.owner().filter(|&id| id != role::SUPERUSER)?;
        let address = self.owner_address();
        Some(SharedDependency {
            _key: (i64::from(db) << 32) | i64::from(address.object_id),
            dbid: db,
            classid: address.class_id,
            objid: address.object_id,
            objsubid: 0,
            refclassid: Role::DEF.oid,
            refobjid: owner,
            deptype: "o".into(),
        })
    }
}

impl OwnedRecord for Class {
    fn owner_address(&self) -> ObjectAddress {
        self.declared_address()
    }

    fn owner(&self) -> Option<Oid> {
        (!matches!(self.relkind.as_str(), "i" | "I" | "t")).then_some(self.relowner)
    }
}

impl OwnedRecord for TypeDefinition {
    fn owner(&self) -> Option<Oid> {
        self.is_declared_scalar().then_some(self.typowner)
    }
}

impl OwnedRecord for Namespace {
    fn owner(&self) -> Option<Oid> {
        Some(self.nspowner)
    }
}

impl OwnedRecord for Proc {
    fn owner(&self) -> Option<Oid> {
        Some(self.proowner)
    }
}

impl OwnedRecord for Statistics {
    fn owner(&self) -> Option<Oid> {
        Some(self.stxowner)
    }
}

impl OwnedRecord for Publication {
    fn owner(&self) -> Option<Oid> {
        Some(self.pubowner)
    }
}

impl Writer<'_> {
    pub(super) fn change_owned<T: OwnedRecord>(
        self,
        old: Option<&T>,
        new: Option<&T>,
    ) -> Result<(), Error> {
        let edge = |row: &T| row.owner_dependency(Oid(self.read.db.0));
        let before = old.and_then(edge);
        let after = new.and_then(edge);
        self.change(old, new)?;
        if before != after {
            if let Some(edge) = &after {
                self.pin_role(edge.refobjid)?;
            }
            self.change(before.as_ref(), after.as_ref())?;
        }
        Ok(())
    }
}

// Roll back the locks for a candidate whose dependency vanished during
// the wait, just as shdepDropOwned releases the object's deletion lock.
#[derive(Debug, thiserror::Error)]
#[error("selected ownership dependency no longer exists")]
struct DependencyGone;

impl CatalogEdit<'_> {
    fn owned_sources(&self, names: &[&str], action: &str) -> Result<Vec<Oid>, Error> {
        let read = self.writer().read;
        names.iter().map(|&name| {
            let id = read.role_id(name)?;
            if !read.role_privilege(self.actor, id, "USAGE")? {
                return Err(Error::RolePermission(format!("{action} objects"), format!(
                    r#"Only roles with privileges of role "{name}" may {action} objects owned by it."#
                )));
            }
            Ok(id)
        }).collect()
    }

    fn check_removable_source(read: Reader<'_>, id: Oid, action: &'static str) -> Result<(), Error> {
        if id < Oid(FIRST) {
            return Err(Error::PinnedOwnership(action, read.require::<Role>(id)?.rolname));
        }
        Ok(())
    }

    pub fn prepare_drop_owned(&self, storage: &impl catalog_storage::SchemaChange, names: &[&str])
        -> error::Result<Vec<ObjectAddress>> {
        let sources = self.owned_sources(names, "drop")?;
        let mut roots = BTreeSet::new();
        for source in sources {
            let scan = storage.view()?;
            let read = self.catalog.local(scan.as_ref());
            Self::check_removable_source(read, source, "drop")?;
            // One scan per input role. Later commits cannot extend a scan
            // already in progress, but can contribute to the next role.
            for edge in read.all::<SharedDependency>()? {
                if edge.refclassid != Role::DEF.oid || edge.refobjid != source { continue; }
                let shared = edge.dbid == Oid::INVALID && edge.deptype == "a" &&
                    (edge.classid == Database::DEF.oid || edge.classid == Membership::DEF.oid);
                if !shared && edge.dbid != Oid(read.db.0) { continue; }
                let obj = ObjectAddress::whole(edge.classid, edge.objid);
                if roots.contains(&obj) { continue; }
                let outcome = storage.with_savepoint(|| {
                    self.process_drop_dependency(storage, &edge, obj, scan.version())
                });
                match outcome {
                    Ok(true) => { roots.insert(obj); }
                    Ok(false) => {}
                    Err(e) if e.is::<DependencyGone>() => {}
                    Err(e) => return Err(e),
                }
            }
        }
        Ok(roots.into_iter().collect())
    }

    fn process_drop_dependency(&self, storage: &impl catalog_storage::SchemaChange, edge: &SharedDependency,
        obj: ObjectAddress, observed: u64) -> error::Result<bool> {
        use catalog_storage::RowLockResult;
        loop {
            let snapshot = storage.view()?;
            let current = self.catalog.edit(storage, snapshot.as_ref()).with_search_path(self.path).as_role(self.actor)?;
            let w = current.writer();
            if w.read.get::<SharedDependency>(edge._key)?.as_ref() != Some(edge) {
                return Err(DependencyGone.into());
            }
            if edge.deptype == "a" && edge.classid != Membership::DEF.oid {
                let name = w.read.require::<Role>(edge.refobjid)?.rolname;
                match current.revoke_object_grants(obj, &[&name]) {
                    Err(Error::Transaction(error::transaction::Failure::StaleSchema)) => continue,
                    result => result?,
                }
                return Ok(false);
            }
            let member = edge.classid == Membership::DEF.oid && edge.deptype == "a";
            if !member && edge.deptype != "o" { return Err(Error::InvalidCatalog.into()); }
            if member || edge.classid == DefaultAcl::DEF.oid {
                let def = if member { Membership::DEF } else { DefaultAcl::DEF };
                let key = row_store::key(i64::from(edge.objid));
                match storage.lock_row(def.tablet(w.read.db), &key, snapshot.version())? {
                    RowLockResult::Deleted => return Err(DependencyGone.into()),
                    RowLockResult::Updated => continue,
                    RowLockResult::Locked => {}
                }
            } else {
                match current.edit_owner(obj, None) {
                    Err(Error::Transaction(error::transaction::Failure::StaleSchema)) => continue,
                    result => result?,
                }
            }
            // Recheck the original tuple version after taking the object's
            // lock. A change away and back can have identical field values.
            let key = row_store::key(edge._key);
            if !matches!(storage.lock_row(SharedDependency::DEF.tablet(GLOBAL), &key, observed)?, RowLockResult::Locked) {
                return Err(DependencyGone.into());
            }
            if member {
                w.remove_membership(&w.read.require::<Membership>(edge.objid)?)?;
            }
            return Ok(!member);
        }
    }

    pub fn reassign_owned(&self, names: &[&str], to: &str) -> Result<(), Error> {
        let read = self.writer().read;
        let sources: BTreeSet<_> = self.owned_sources(names, "reassign")?.into_iter().collect();
        let id = read.role_id(to)?;
        if !read.role_privilege(self.actor, id, "SET")? { return Err(Error::CannotSetRole(to.into())); }
        if let Some(first) = sources.first() {
            Self::check_removable_source(read, *first, "reassign ownership of")?;
        }
        let mut roots = BTreeSet::new();
        for edge in read.all::<SharedDependency>()? {
            if edge.dbid == Oid(read.db.0) && edge.refclassid == Role::DEF.oid && edge.deptype == "o" &&
                sources.contains(&edge.refobjid) && edge.refobjid != id {
                roots.insert(ObjectAddress::whole(edge.classid, edge.objid));
            }
        }
        for obj in roots { self.edit_owner(obj, Some(id))?; }
        Ok(())
    }

    fn edit_owner(&self, object: ObjectAddress, target: Option<Oid>) -> Result<(), Error> {
        let writer = self.writer();
        let read = writer.read;
        let id = object.object_id;
        match object.class_id {
            kind if kind == Class::DEF.oid => {
                let row = self.lock_relation_path(read.require::<Class>(id)?, AccessExclusive)?;
                if let Some(owner) = target {
                    writer.transfer_relation(row, owner)?;
                }
            }
            kind if kind == TypeDefinition::DEF.oid => {
                let row = read.require::<TypeDefinition>(id)?;
                if row.typtype == "c" {
                    let class = read.require::<Class>(row.typrelid)?;
                    if class.declared_address() != object {
                        return Err(Error::InvalidCatalog);
                    }
                    let class = self.lock_relation_path(class, AccessExclusive)?;
                    if let Some(owner) = target {
                        writer.transfer_relation(class, owner)?;
                    }
                    return Ok(());
                }
                self.lock_record(&row, ObjectLockKind::Type, AccessExclusive)?;
                if row.typtype == "r" {
                    let multi = read.require::<RangeDefinition>(id)?.rngmultitypid;
                    self.lock_scalar_type(&self.bound_type(multi)?, AccessExclusive)?;
                }
                if let Some(owner) = target {
                    writer.transfer_type(id, owner)?;
                }
            }
            kind if kind == Proc::DEF.oid => {
                self.edit_record_owner::<Proc>(
                    id,
                    ObjectLockKind::Procedure,
                    target,
                    |p, owner| p.proowner = owner,
                )?;
            }
            kind if kind == Namespace::DEF.oid => {
                self.edit_record_owner::<Namespace>(
                    id,
                    ObjectLockKind::Namespace,
                    target,
                    |ns, owner| ns.nspowner = owner,
                )?;
            }
            // Defaults describe a creator's future objects. They remain
            // with that creator even if existing objects change owners.
            kind if kind == DefaultAcl::DEF.oid => {}
            kind if kind == Statistics::DEF.oid => {
                let row = self.lock_statistics(id)?;
                if let Some(owner) = target {
                    let mut next = row.clone();
                    next.stxowner = owner;
                    writer.change_owned(Some(&row), Some(&next))?;
                }
            }
            kind if kind == Publication::DEF.oid => {
                let row = read.require::<Publication>(id)?;
                self.lock_record(&row, ObjectLockKind::Publication, AccessExclusive)?;
                if let Some(owner) = target {
                    let mut next = row.clone();
                    next.pubowner = owner;
                    writer.change_owned(Some(&row), Some(&next))?;
                }
            }
            _ => return Err(Error::InvalidCatalog),
        }
        Ok(())
    }

    fn edit_record_owner<T: OwnedRecord + AclRecord>(
        &self,
        id: Oid,
        kind: ObjectLockKind,
        target: Option<Oid>,
        assign: impl FnOnce(&mut T, Oid),
    ) -> Result<(), Error> {
        let writer = self.writer();
        let old = writer.read.require::<T>(id)?;
        self.lock_record(&old, kind, AccessExclusive)?;
        if let Some(owner) = target {
            let mut next = old.clone();
            assign(&mut next, owner);
            writer.transfer_acl(&old, &mut next)?;
            writer.change_owned(Some(&old), Some(&next))?;
        }
        Ok(())
    }
}
