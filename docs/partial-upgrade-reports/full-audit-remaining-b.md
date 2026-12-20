# Partial 全量审计剩余 B 组

审计日期：2026-12-20。范围为任务指定的 43 个条目，按 catalogue ID 顺序。逐条读取 catalogue 的 `status`、`coverage`、`from`、`draft_modules`、`propositions` 和 `note`，并核对 `from` 中的上游模块/声明是否能覆盖父条目的完整命题。未修改 catalog、Lean、queue 或生成文件。

## 判定

这组没有可直接升级为 `full` 的条目。`imported-improved` 条目有可定位的上游声明，但其假设、量词、域或结论只覆盖父理论的局部版本。`proved-partial` 条目没有 exact upstream import，只有本地受限模型或条件结果。`PS-04` 是 imported-statement-extended，仍是猜想声明而非证明。

| ID | exact source / local evidence | 假设、量词、域与结论核对 | 分流 |
|---|---|---|---|
| NE-22 | BoltzmannGaussian `paperAIntendedPreparedDatum_cutoffMildPositiveMeasureEndpoint` | 只对 supplied cutoff mild solution、给定 datum/time 和 strict characteristic gap。解存在性、自由输运特征和 Boltzmann 方程未由定理推出。 | import 后仍 partial |
| NP-02 | Stoodfast `Nuclear.AlphaDecay` | Gamow 半衰期及 WKB barrier formula 作为定义输入，仅证明 bracket 渐近。穿透积分和 Coulomb 模型未证明。 | import 后仍 partial |
| NP-11 | PhyslibAlpha `AngularMomentum.SelectionRules` | triangle/parity selection rules 需 rank、photon multipole parity 等显式假设。标题中的 Weisskopf transition-rate estimates 没有上游声明。 | import 后仍 partial |
| NP-15 | Englib `Resources.Nuclear.PointKinetics`, `Xenon`, `KEff` | point-kinetics、slow branch 和特定 iodine-xenon equilibrium。非线性 reactor、一般 feedback、完整 poisoning dynamics 未覆盖。 | import 后仍 partial |
| NR-04 | FormalChem `M3-IsotopeAndStability` | 只取固定 A 等 isobar 上的 charge-dependent quadratic。volume/surface/pairing terms 与经验拟合未声明。 | import 后仍 partial |
| OR-07 | stereolib `TetraStereo...final_outcome_iff`, aromatic Kekulé invariance | 仅 acyclic/single-bond、distinguishable root、rigid calibrated/terminal-twin 及 certified exact Kekulé domain。一般 CIP 分子域不在量词内。 | import 后仍 partial |
| PL-02 | Stoodfast `Chemistry.Electrolyte` | finite ion species、mean-field point ions、uniform dielectric、positive parameters，且只是一维 planar linearized PB profile。三维 Yukawa/general boundary/nonlinear PB 未覆盖。 | import 后仍 partial |
| PP-01 | PhyslibAlpha `...GaugeBoson.Realization.FieldStrength` | formal gauge-jet algebra 中的 adjoint covariance/antisymmetry。未量化 smooth spacetime connections、Yang–Mills equations 或 Bianchi identity。 | import 后仍 partial |
| PP-06 | Physlib `CKMMatrix.StandardParameterization`, `Invariants` | 3×3 unitary matrix 的 rephasing parameterization，unitarity 是定义。未证明 mass diagonalization、phase non-removability 或 n-generation count。 | import 后仍 partial |
| PP-09 | Physlib `StandardModel.HiggsBoson.Basic`, `Potential` | Higgs orbit/stabilizer 和 potential minima。没有 gauge-boson mass matrix、massless photon 或 mW=mZ cos θW 的结论。 | import 后仍 partial |
| PP-12 | Physlib anomaly-cancellation modules | hypercharge obligations are definitions/solution-space identities, with RH neutrino extensions. Triangle derivation、SU(3)^3 与 Witten SU(2) anomaly 未覆盖。 | import 后仍 partial |
| PP-17 | Physlib `TwoHDM.GramMatrix`, `Potential` | two-doublet Gram orbit and boundedness on forward cone. Gauge-invariant polynomial invariant theorem、vacuum classification 和 CP breaking 未覆盖。 | import 后仍 partial |
| PS-04 | FormalChem `CONJ-SquareLatticeSAW` | exponent 11/32 是 square-lattice conjecture declaration. Nienhuis honeycomb O(n) analysis 不证明该 lattice 的 universality/asymptotic。 | 需新证明/保留声明 |
| QA-06 | axiomatic-qft `spin_statistics_of_spectrumCondition` | Wightman distributions with global η, ε, positivity, covariance, locality and one nonzero W2 component. Reconstruction, mixed field-dependent signs, and non-vacuity absent. | import 后仍 partial |
| QA-09 | PhyslibAlpha Lueders/measurement plus FQChem repeatability | rank-one finite orthonormal-family Born rule and JB-algebra compression. General density-operator projectors and repeatability theorem are absent. | import 后仍 partial |
| QA-24 | CSDDamping amplitude-damping declarations | explicit 2×2 map gives trace, composition and selected limits. Complete positivity and GKSL generator are not conclusions. | import 后仍 partial |
| QA-32 | SupportLeakageSSH GKLS leakage declarations | finite real matrices, transpose, Q idempotent, rho=RRᵀ and instantaneous leakage. Complex-Hermitian and finite-time invariance are outside scope. | import 后仍 partial |
| QD-03 | PhyslibAlpha `TightBindingChain.Current.MandelstamTamm` | static inequality for one open tight-binding chain with position X. No general observable theorem in this import and no dynamical orthogonalization-time result. | import 后仍 partial |
| QD-08 | FQChem LieTrotter/SplitOperator | bounded Banach-algebra Lie product, telescoping defect and unitary VTV only. Explicit commutator error orders, Suzuki higher orders and unbounded generators absent. | import 后仍 partial |
| QF-04 | LeanCondensedMatter Dyson series/Volterra/Wick declarations | finite interval bounded interaction and finite-mode thermal Wick coefficients. Relativistic S-matrix, external legs, continuum and renormalized QED rules absent. | import 后仍 partial |
| QF-06 | axiomatic-qft Wightman PCT/Jost declarations | PCT under stated spectrum/locality hypotheses in an unvetted distribution framework. Reconstruction and non-vacuity are not established. | import 后仍 partial |
| QF-10 | Hilbert6 Reeh–Schlieder declarations | Haag–Kastler diamonds assume weak additivity, positive energy and global/local cyclicity. This is not a Wightman reconstruction or unconditional theorem. | import 后仍 partial |
| QF-12 | Hilbert6/AQFTLean net declarations | isotony and locality are structure axioms, with derived composite embeddings and causality. Existence/uniqueness of physical nets is not proved. | import 后仍 partial |
| QF-18 | PhyslibAlpha QED gauge/Lorentz/jet completeness | formal photon/electron jet algebra and U(1)/SL(2,C) invariance. No action integral, quantization, renormalizability or electron-inclusive completeness theorem. | import 后仍 partial |
| QF-20 | local `draft_modules` only, no `from` | Källén–Lehmann drafts cover supplied projection/atomic/1+1 restricted constructions. General continuum mass-shell disintegration and field-theoretic representation remain open. | 需新证明 |
| QF-21 | local `draft_modules` only, no `from` | Coleman–Mandula draft uses analytic S-matrix, mass gap and finite particle assumptions, with a finite kinematic obstruction. Full theorem hypotheses and algebraic conclusion are not assembled. | 需新证明 |
| QF-22 | local drafts only, no `from` | Weinberg–Witten-style bounds are restricted to supplied one-particle helicity/current limits. Original distributional charge construction and full theorem are absent. | 需新证明 |
| QF-24 | local drafts only, no `from` | QF-202/QF-132.2 gives conditional boost–modular and 1+1/3+1-dimensional strip/rapidity pieces. The identification with field-mode overlaps, distributional KMS condition and wedge-algebra statement remain open. | 需新证明 |
| QF-25 | local drafts, including QF-203 | one-loop spinor QED constant homogeneous electric field with external field and supplied mode formula. No scalar QED, back-reaction or inhomogeneous field. | 需新证明 |
| QF-27 | local ghost/gauge-fixing drafts only | finite-dimensional compact-group action with supplied transverse slice/orbit weight. Faddeev–Popov/BRST assembly and global slice existence remain hypotheses. | 需新证明 |
| QF-29 | local finite zero-source and Wilson-lattice drafts | finite site-group orbit average and selected compact Wilson lattice results. General Elitzur theorem and continuum gauge theory are not established. | 需新证明 |
| QF-31 | local Gell-Mann–Low endpoint drafts | finite-dimensional nondegenerate H0 with adiabatic switching and conditional limit. Existence of limit, ground-state identification and field-theory version need extra assumptions. | 需新证明 |
| QF-32 | local one-loop threshold/discontinuity drafts | scalar graphs and supplied propagator formulas yield restricted cut/discontinuity identities. Full perturbative unitarity and general optical theorem are not proved. | 需新证明 |
| QF-33 | local Ward–Takahashi drafts | formal QED vertex identity and tree/finite weighted loop checks assume gauge-preserving regularization. All-order continuum renormalization and nonabelian Slavnov–Taylor identities absent. | 需新证明 |
| QF-50 | GravBootstrap `g0_nonneg`, `g2_le_half_g0` | finite state list, real m²≥1, even integer spins and nonnegative weights. Continuum dispersion and higher moment/Hankel bounds absent. | import 后仍 partial |
| QI-01 | Physlib/AxQMLib von Neumann entropy declarations | Physlib and AxQMLib use different finite-dimensional entropy definitions. Bounds, unitary invariance and concavity are split across definitions, with concavity requiring strictly positive mixture spectrum. Zero-eigenvalue mixtures and a single unified entropy theorem are absent. | import 后仍 partial |
| QI-06 | LocalityLean `qudit.Bounds.liebRobinson_cone` | finite qudit sites and finite Hermitian interaction family with bounded geometry and r≥1. Infinite lattices, unbounded interactions and sharp general LR theorem absent. | import 后仍 partial |
| QI-125 | local tableau simulation drafts, no `from` | tableau-input stabilizer simulation split from circuit-input QI-25. One-row and selected simulation lemmas do not establish synthesis and full complexity theorem. | 需新证明 |
| QI-13 | FQChem `Complexity.SearchOptimality` declarations | fqchem proves Zalka sharpness only for one marked item, equal-prior average success and phase-oracle model, plus Grover upper law. Bounded-error/worst-case and multiple-marked-item lower bounds are absent. | import 后仍 partial |
| QI-14 | Lean-QIT `PPT.isPPT_of_isSeparable` | only separable ⇒ PPT implication. Converse, dimensions, and entanglement/separability characterization absent. | import 后仍 partial |
| QI-16 | AxQMLib `StateMajorization` | spectral majorization ↔ one-way reduced-state measurement predicate. General LOCC protocol trees and arbitrary bipartite pure-state conversion are absent. | import 后仍 partial |
| QI-18 | Physlib `JensenOperatorInequality` | bounded operators on a nontrivial complex Hilbert space with positive spectra and X*X+Y*Y≤1, and all-dimensions operator convexity. No general matrix/CP-map or domain-free Jensen theorem. | import 后仍 partial |

结论：43/43 均不能按现有 exact declaration 直接升级为 `full`。其中 PS-04 仍为 conjecture statement，QF-20–QF-33（除 QF-50）及 QI-125 只有本地受限证明草稿，必须先完成 statement/proof/test、编译和 comparator，再考虑状态迁移。其余条目可记录 proposition-level import，但父条目应保留 `partial`。
