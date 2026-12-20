# Quantum partial-upgrade search round 2 handoff

Date: 2026-12-20

Scope checked: `QuantumDynamics` (catalogue `10_QuantumDynamics.toml`) and `QuantumFieldTheory` (catalogue `37_QuantumFieldTheory.toml`). `QuantumInformation` was not scanned.

No clean candidate was available for an honest one-entry assembly. Both target catalogues have uncommitted edits. The existing proof-side files associated with the partial entries are also concurrently modified, including `Coelestis/QuantumDynamics/DysonAbsoluteConvergence.lean`, `Coelestis/QuantumDynamics/StrangSplittingError.lean`, and the existing QuantumFieldTheory proof modules. In addition, the current worktree contains untracked statement/test/proof assembly files in both target directions, including the `Magnus*` files under QuantumDynamics and `ElitzurParentAssembly.lean`, `KallenLehmann*`, `KleinGordon*`, and related files under QuantumFieldTheory.

The catalogue mtime confirms active concurrent curation (`catalog/37_QuantumFieldTheory.toml` at 2026-12-20 02:31:58). The newest target proof-side file is `Coelestis/QuantumFieldTheory/ElitzurParentAssembly.lean` at 02:37:09, and the target QuantumDynamics assembly files are also from the same active window. Since selecting any of these would overlap another in-progress change, no source, proof, test, catalogue entry, queue record, root import, or sandbox receipt was changed in this round.

Suggested next step for the next round: rerun the status and mtime scan after the current QuantumDynamics/QuantumFieldTheory batch settles, then select an entry whose catalogue, statement, proof, and test paths are all clean in `git diff` and whose parent scope is explicit.
