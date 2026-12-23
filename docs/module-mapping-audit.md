# Coelestis module mapping audit

Run `python3.11 scripts/audit_module_mapping.py` to regenerate a read-only
inventory.  The checker compares every `Coelestis/<Direction>/<File>.lean`
with catalogue `module`, `draft_modules`, and local `Coelestis.*` declaration
anchors in `lean`.  It does not create catalogue records, infer ownership,
remove files, or change scientific status.

The current checkout contains 1,921 local proof files.  The dynamic report is
the source of the current counts because concurrent proof work can change the
inventory.  The 39 component-file list and 186 unreferenced-file count in the
22 December handoff used a narrower historical classification.  This checker
keeps the complete list and makes that classification explicit rather than
silently reproducing a stale number.

`Coelestis/CondensedMatter/HaldaneValleyPartitionChern.lean` remains an
uncatalogued proof draft without a statement mirror or test.  The handoff
records an orientation-dependent scientific issue, so adding a statement or
test requires a reviewed scope decision.  This audit intentionally leaves that
decision open.

The complete current follow-up checklist is in [module-orphan-audit.md](module-orphan-audit.md). Entries there are administrative items awaiting registration or internal archiving only. They do not imply ownership, scientific acceptance, or a required catalogue status.
