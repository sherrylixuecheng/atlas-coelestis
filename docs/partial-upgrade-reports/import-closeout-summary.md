# Imported-improved 收尾汇总


## 2026-12-20 imported-improved closeout

Three catalog batches reviewed all 153 entries previously labelled `imported-improved` with partial coverage. No entry had an exact upstream declaration covering the complete parent scope, so none was safely converted to plain `imported`. They remain frozen as partial with proposition-level source mappings.

The audit also corrected two data issues:

- Missing `coverage="partial"` fields were added to records in batch A.
- `NP-01` was corrected from an overstated `coverage="full"` to `coverage="partial"`, because its upstream source proves the exponential solution but not the ODE uniqueness claim described by the entry.

The live catalogue now reports 154 `imported-improved` partial records, 86 `proved-partial` records and 3 `imported-statement-extended` partial records, for 243 partial records total. The increase is a correction of an over-optimistic full label, not a new scientific result.

Reports:

- [import-closeout-a.md](import-closeout-a.md)
- [import-closeout-b.md](import-closeout-b.md)
- [import-closeout-c.md](import-closeout-c.md)
