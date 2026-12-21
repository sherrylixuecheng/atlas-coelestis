# MK-12 scope-closed child audit

日期：2026-12-20

## Decision

本轮只保留审计报告，不新增 statement/proof/test，也不修改 catalogue、proof queue、根导入或生成快照。共享工作树中已有多处并发修改，`catalog/55_Microstructure.toml`、`Coelestis.lean`、`CoelestisStatements.lean` 和 `CoelestisTest.lean` 均处于修改状态，因此不能把 MK-12 的现有文件当作本轮独立、可验证的提交边界。

MK-12 仍应保持 `proved-partial`。已有结果可以支持一个有限的 spherical one-sided quasistatic child，但当前目录中已经存在覆盖这些声明的独立条目和 assembly，重新登记会重复已有 scope。

## Scope freeze

冻结的可复用版本是：半径 `R > 0` 的球形界面，外部一侧 quasistatic diffusion，给定远场驱动 `Δ`、Gibbs–Thomson 参数 `Γ` 和 mobility `M`。只接受显式给定的 radial field、单个 sectoral spherical mode 及其 separated exterior extension。冻结版本不包括自由边界方程的完整推导、所有角向模态的 completeness、内部扩散、two-sided problem、moving-boundary beyond quasistatic、或 nonlinear stability。

## Coverage matrix

| Scope component | Existing artifact | Coverage | Reuse decision |
|---|---|---|---|
| Radial exterior profile and interface derivative | `Microstructure.SphericalMullinsSekerkaFlux` (MK-27.1–27.2) | proved, explicit radial solution | reusable |
| One-sided mode law and threshold | `Microstructure.MullinsSekerkaOneSided` (MK-23.1–23.4) | proved, scalar mode input | reusable |
| Separated exterior harmonic and traces | `Microstructure.MullinsSekerkaSeparatedHarmonics` (MK-36.1–36.2) | proved under angular-eigenfunction hypotheses | reusable |
| Explicit sectoral mode | `Microstructure.MullinsSekerkaSectoralModes` (MK-38.1, with local declarations) | proved for the chosen sectoral ansatz | reusable |
| Axisymmetric curvature derivative | `Microstructure.MullinsSekerkaAxisymmetricCurvature` (MK-48.1–48.2) | proved local curvature calculation | reusable, separate child |
| Quadrupole harmonic witness | `Microstructure.MullinsSekerkaHarmonicQuadrupole` (MK-37.1–37.3) | proved explicit `m = 1` witness | reusable, separate child |
| Finite-mode and parent assembly | `MullinsSekerkaFiniteModeInstability.lean`, `MullinsSekerkaParentAssembly.lean` | assembly exists locally, but the parent test is only a `True` witness | do not promote in this pass |
| Full MK-12 claim | catalogue entry MK-12 | absent | retain `proved-partial` |

## Why no promotion was made

The existing MK-23, MK-27, MK-36, MK-37, MK-38 and MK-48 entries already partition the finite spherical evidence. A new child would either duplicate those proposition sets or silently claim the missing free-boundary derivation and mode completeness. The local `MullinsSekerkaParentAssembly` combines a threshold equivalence, but its test does not provide a non-vacuity or known-answer check for the assembled theorem. The shared worktree also prevents a clean statement/proof/test and comparator gate attributable solely to this audit.

No catalogue or proof-queue update is justified. A later promotion would need a separately owned child proposition set, a nontrivial test, targeted Lake build, permitted-axiom check, and unsandboxed comparator run, with proof author recorded exactly as `GPT-6.2 Sol medium`.
