# CertifiedGaps

Selected from [v1.0.0](https://github.com/LionSR/CertifiedGaps/tree/b5791b74b8c585e717561b543e271a38c656eedb) at commit `b5791b74b8c585e717561b543e271a38c656eedb`. Upstream Lean `v4.36.0-rc1`.

The [repository licence](LICENSE) grants MIT for code and data. The six retained Lean headers also identify the inherited thermal-mpo-gap contributors and Apache 2.0 terms. The [Apache terms](LICENSE.upstream) and [adjacent upstream notice](NOTICE.upstream) are retained. That notice refers to the upstream project's Julia reproduction files, which are outside this selection.

Selected module and dependency closure

- `code/lean/CertifiedGaps/PurityCriterion.lean` as `CertifiedGaps.PurityCriterion`
- `code/lean/CertifiedGaps/Local/SpinOne.lean` as `CertifiedGaps.Local.SpinOne`
- `code/lean/CertifiedGaps/Transfer/PiTensor.lean` as `CertifiedGaps.Transfer.PiTensor`
- `code/lean/CertifiedGaps/Ring/Hamiltonian.lean` as `CertifiedGaps.Ring.Hamiltonian`
- `code/lean/CertifiedGaps/Heisenberg/Hamiltonian.lean` as `CertifiedGaps.Heisenberg.Hamiltonian`
- `code/lean/CertifiedGaps/Heisenberg/Gap.lean` as `CertifiedGaps.Heisenberg.Gap`

Each path below qualifies `mul_apply` and `one_apply` as `Matrix.mul_apply` and `Matrix.one_apply` so proof tactics select the matrix entry lemmas under Atlas's Lean/Mathlib v4.37.0-rc2. Both changes are confined to proof scripts. Fixer: Claude Opus 5.5 medium (unrecorded; credited at the owner's direction, 2026-12-23).

- `CertifiedGaps/Ring/Hamiltonian.lean` from `code/lean/CertifiedGaps/Ring/Hamiltonian.lean`
- `CertifiedGaps/Transfer/PiTensor.lean` from `code/lean/CertifiedGaps/Transfer/PiTensor.lean`

The catalogue selects the named declarations below. Co-located declarations travel with their modules.

- [CertifiedGaps.SpinOneHeisenberg.gapGT_of_inputs](https://github.com/LionSR/CertifiedGaps/blob/b5791b74b8c585e717561b543e271a38c656eedb/code/lean/CertifiedGaps/Heisenberg/Gap.lean#L77)
- [CertifiedGaps.SpinOneHeisenberg.gapGT_log_twenty](https://github.com/LionSR/CertifiedGaps/blob/b5791b74b8c585e717561b543e271a38c656eedb/code/lean/CertifiedGaps/Heisenberg/Gap.lean#L93)

Build in Atlas with `lake build CertifiedGaps`.
