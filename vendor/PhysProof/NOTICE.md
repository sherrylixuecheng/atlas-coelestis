# NOTICE — Third-Party Material and License Exceptions

PhysProof's original content is dedicated to the public domain under
[CC0 1.0 Universal](LICENSE). **CC0 can only waive the project's own
rights.** The third-party material below is not covered by that dedication;
each entry retains its own license and copyright notice.

## Redistributed in this repository

| Material | Location | License | Notes |
|----------|----------|---------|-------|
| Mathlib PR #37297 material (Schur product theorem, by TJHeeringa) | `PhysProof/Mathlib/SchurHadamard.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Partial backport retained under `PhysProof.SchurHadamard`. |
| AxiomMath/Stacks `StacksCore/Tactic` attribute helpers (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Util/PhysTagAttribute.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`). |
| AxiomMath/Stacks `StacksCore/Topology` cover and basis lemmas (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Topology/StacksCoreCover.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`); consumed by `PhysProof/Geometry/FiberBundle/LocalTriviality.lean` (`exists_relatively_compact_refinement`). |
| OpenAI math modular recovery, Cook–Levin tableau, and counter simulation modules | `PhysProof/Analysis/ModularTheory/`, `PhysProof/Foundations/Complexity/CookLevin/`, `PhysProof/Foundations/Computability/CounterUniversality/` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted from https://github.com/openai/math (commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`); see each directory's `NOTICE.md`. |
| PrimeNumberTheoremAnd complex analysis support (by Matteo Cipollina, Stefan Kebekus) | `PhysProof/Analysis/ComplexAnalysis/Hadamard/`, `PhysProof/Analysis/ComplexAnalysis/Residues/` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Derived from PrimeNumberTheoremAnd; see each directory's `NOTICE.md`. |
| Timeroot/Lean-QuantumInfo (53-file transitive closure, by Alex Meiburg et al.) | `vendor/lean-quantuminfo/` | MIT — [vendor/lean-quantuminfo/LICENSE](vendor/lean-quantuminfo/LICENSE) | Copyright (c) 2024 Alex Meiburg. Vendored subset (`ClassicalInfo/` and `QuantumInfo/`, 53 files) from Lean v4.36.0-rc2 compatibility rev `9eed7dc0387f29f24f6f746163d4d9613de0c680` of https://github.com/Timeroot/Lean-QuantumInfo. |

## Dependencies (linked, not redistributed)

| Material | Reference | License | Notes |
|----------|-----------|---------|-------|
| Mathlib | `.lake/packages/mathlib` (`lake-manifest.json`, not committed) | Apache-2.0 | Build dependency (`v4.36.0-rc2`). |

## Note on per-file boilerplate headers

Some original in-house Lean files retain Mathlib-style Apache-2.0 header boilerplate.
The repository-level CC0 1.0 dedication and the third-party license exceptions listed
above govern.
