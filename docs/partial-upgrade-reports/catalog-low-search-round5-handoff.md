# Low-catalogue partial-upgrade search round 5 handoff

Date: 2026-12-20

## Scope checked

Scanned catalogues `01_QuantumFoundations.toml` through `18_Thermodynamics.toml` for
`status="proved-partial"`. Only two entries occur in this range:

- `QD-11` in `catalog/10_QuantumDynamics.toml`, Magnus expansion and its convergence criterion.
- `TH-35` in `catalog/18_Thermodynamics.toml`, the Masanes--Oppenheim quantitative third law.

Both are excluded from a clean upgrade in this round because they are actively being
edited in the shared worktree. The two catalogue files have uncommitted diffs. The
QuantumDynamics side has modified `DysonAbsoluteConvergence.lean` and
`StrangSplittingError.lean`, plus untracked `Magnus*` statement, proof and test files.
The Thermodynamics side has modified `CoolingWorkLadder.lean`, plus untracked cooling
assembly files and other concurrent Thermodynamics statement/proof/test files.

Catalogue mtimes are `catalog/10_QuantumDynamics.toml` at 2026-12-19 23:38:16 and
`catalog/18_Thermodynamics.toml` at 2026-12-20 00:33:50, within the active batch window.
Thus neither entry has a clean catalogue/statement/proof/test set for an honest
one-entry assembly. No Lean source, catalogue entry, proof queue, root import, or
sandbox receipt was changed in this round.

## Next step

Repeat the low-catalogue scan after the QuantumDynamics and Thermodynamics batches
settle. Select an entry only when its catalogue and all associated statement, proof,
and test paths are clean in `git diff`; preserve the parent scope outside any child
assembly.
