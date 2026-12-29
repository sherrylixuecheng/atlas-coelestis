# Imported work

Atlas tracks imported third-party Lean formalizations across three complementary documents:

| Document | Role |
|---|---|
| [`docs/generated/libraries.md`](generated/libraries.md) | Generated index of all registered upstream repositories (`census/libraries.toml`), commit pins, integration modes (`vendored` vs. `require`), and catalogue usage counts |
| [`docs/generated/source-licenses.md`](generated/source-licenses.md) | Generated register of recorded licences and preserved `vendor/<lib>/LICENSE`, `NOTICE`, and `PORTING.md` files |
| **`docs/imports.md` (this file)** | Human-curated admission log and scope notes: summarizes the initial major `vendor/` ports below, followed by batch-by-batch admission notes for selectively imported upstream propositions |

For new public physical-science results, start with the
[GitHub sweep](../scripts/survey/README-sweep.md) and follow the
[admission guide](../scripts/survey/ADMISSION.md). Compare the selected
declaration, hypotheses and fixed upstream revision with the catalogue and
existing imports. The guide separates preparation, verification and explicit
application. A successful build does not establish scientific fidelity or
independent human review.

### Selected scope clarifications

- **VR-03** now also indexes five Physlib results (VR-03.7–11) after a
  [compatibility update](../vendor/physlib/PORTING.md). They establish domain membership, the
  multidimensional eigenvalue equation, orthonormality and the pointwise
  one-dimensional Schrödinger equation. The one-dimensional completeness
  theorem takes Plancherel's identity as an explicit hypothesis. It gives no
  multidimensional completeness result. Human scientific review is pending.
- **MD-01** distinguishes volume preservation for an injective Hamiltonian flow
  from the determinant of a discrete Verlet step.
- **DF-24** concerns uniform control of two quadratic response forms for a periodic
  electron gas. Its Sobolev threshold makes no claim about the nonlinear functional.

This library is pinned to Lean v4.37.0-rc2 / Mathlib 0c200c9b. FormalChem and lean_dft are on
v4.36.0 and Physlib (which lean_dft requires) is on v4.37.0; none has an rc2 release, so they cannot
be required directly: their source is vendored under `vendor/<name>/` with its licence and ported to
rc2.

Counts in the table are retained `.lean` files, including root modules, as of
2026-12-15; they do not imply that every retained file is a selected proposition
or is built by the same target. For selection and port history see each library’s
`PORTING.md` and the [dependency audit](../scripts/survey/ADMISSION.md#workspace-audit).
Several Lake targets now build retained submodules via namespace globs without importing
the upstream umbrella file. Check Atlas, Mathlib and the existing ports before copying a
dependency. Preserve the selected proof, its provenance and licence.

| Library | Status |
|---|---|
| FormalChem | vendored in `vendor/FormalChem/`; 721 Lean files retained; see its `PORTING.md` |
| lean_dft (+ Physlib) | `vendor/lean_dft/` retains 555 Lean files. `vendor/physlib/` retains 1050 from Physlib master `b320f771` across Physlib, PhyslibAlpha and QuantumInfo, excluding the [unused operator example stub](../vendor/physlib/PORTING.md#current-selection). |
| wallpaper-groups | vendored in `vendor/wallpaper-groups/`; 40 Lean files retained |
| stoodfast-lean | vendored in `vendor/stoodfast-lean/`; 69 Lean files retained |
| fqchem | vendored in `vendor/fqchem/` (11 files changed; `Complexity/AaronsonAmbainis` and `integrations/` left out, they need packages we do not import); 89 Lean files retained (208 in the initial port) |
| Englib | vendored in `vendor/Englib/`; 9 Lean files retained |
| LeanCondensedMatter | vendored in `vendor/LeanCondensedMatter/`; 289 Lean files retained |
| Lean-QECert | vendored in `vendor/Lean-QECert/`: the 9-module closure of the Knill–Laflamme recovery theorem (QI-15), 5 files changed (proof repairs only, see its `PORTING.md`); Mathlib only, no `sorry` |
| LiebThirring | 183 modules from the Apache-2.0 upstream library by Scott Armstrong and Amélie Loher, ported to Lean v4.37.0-rc2. MB-15–MB-17 index the kinetic bound with Rumin’s coefficient, Baxter’s inequality, and two forms of Coulomb stability. See [the port record](../vendor/LiebThirring/PORTING.md). |
| YangMillsLatticeCoulomb | One unchanged Apache-2.0 module from Anish Gupta; QF-44.1 indexes the finite-graph stability bound for coercive unit-quaternion gauge frames. See [the import record](../vendor/YangMillsLatticeCoulomb/PORTING.md). |

The table includes the first import batch (2026-12-12) and subsequent imports. Each `PORTING.md` records its upstream revision and porting changes. The selected QICLean and TNLean modules build together in
[`CoelestisImports/QICLean.lean`](../CoelestisImports/QICLean.lean). QuantumInfo and QICLean
declare the same Lean name `Equiv.Perm.permMatrix_mem_unitaryGroup`. Separate import
environments preserve both implementations. [MVCClassification](../CoelestisImports/MVCClassification.lean)
also builds separately because its `EInt` clashes with Mathlib’s. Run
`lake build CoelestisImports` to check all groups.

A census of all Lean work found in the physical sciences, organized by the 55 directions, is in
[`census.md`](generated/census.md) (generated from `census/raw/` by `scripts/build_census.py`). This file covers only
the sources the catalogue already imports.

A proof of ours may be built on an imported result: the catalogue entry is then `proved` and keeps
`from` (QM-02 uses FormalChem's variational principle this way).

A catalogue entry's `from` names where a theory is already formalized. `imported` means the source
covers the theory, `imported-partial` covers part of it, and `imported-statement` means the source
has only a statement with no proof. Before a theorem of ours depends on an imported result, read
that result's hypotheses.

CM-24 imports `ClassicalMechanics.Routh` from lean-mechanics. It covers cyclic momentum
conservation in finite dimension and Routh reduction with one cyclic and one noncyclic
coordinate, assuming a unique differentiable momentum inverse along the solution.
The planar central-force specialization gives the effective potential and radial equation.
The [port record](../vendor/lean-mechanics/PORTING.md) identifies the unchanged upstream
files and their pinned commit.

EA-22 imports the Hertz sphere contact law from lean-mechanics. The
upstream proves the cubic identity for the prescribed contact radius and
that the semi-ellipsoidal pressure carries the applied force. Deriving
the Hertz radius and pressure profile from the elastic half-space
problem remains open.
[Port record](../vendor/lean-mechanics/PORTING.md#ea-22--hertz-sphere-contact).

QF-04.1–QF-04.4 index existing LeanCondensedMatter proofs of uniform convergence of
the bounded Dyson series on a finite interval, existence and uniqueness for its
Volterra equation, and the finite-mode fermionic thermal Wick vacuum-diagram expansion
at each order. The [port record](../vendor/LeanCondensedMatter/PORTING.md) identifies the
pinned source. The relativistic S-matrix and renormalized QED scattering rules remain open.

RQ-01 imports the explicit chiral gamma matrices from Physlib and the matrix Clifford relation
and minimum positive dimension from PhyslibAlpha. The signature is `(+, −, −, −)` over complex
matrices, and the lower bound does not assume Hermiticity.

stoodfast-lean and Englib also supply directions 22, 25, 28 and 30. EC-10 (Nernst and Goldman–Hodgkin–Katz,
`Biochemistry.Membrane`), EC-12 (Donnan), BC-08 (enzyme inhibition and Lineweaver–Burk) and AN-06 (Ostwald dilution
law, strong-acid pH) are `imported`; EC-11 (Levich), EC-13 (Bjerrum, threshold limit only), EC-14 (cell voltage against
temperature, transference cell; its plain Nernst equation duplicates TH-15 and is not mapped), EC-15 (de Levie impedance
limits, formula assumed) and EG-05 (Streeter–Phelps, Englib `Environmental.River`) are `imported-partial`. The
Stern–Geary relation is EC-01.2–EC-01.4. Englib's `Environmental.Plume` and `Environmental.PlanetBalance` prove only
monotonicity and bounds of a formula taken as a definition and are not indexed. NP-15 (point reactor kinetics) uses Englib `Resources.Nuclear.PointKinetics`, `Xenon` and `KEff`; only
exponential-mode solutions of the point kinetics equations are proved. CE-03.4–CE-03.5 (McCabe–Thiele stage-to-stage stepping and the exact rational column check) use Englib `Chemical.Distillation`.

PhyslibAlpha's `CondensedMatter.Crystal.Symmetry` supplies SS-47, the discrete periodic-crystal point-group quotient by translations and the finite unit-cell bond criterion for bond-preserving cell symmetries. The admission is recorded in `CoelestisImports/Admissions/SS_47.lean`; geometric point-group classification remains in SS-02 and SS-10.

wallpaper-groups' `Geometry.GeometricToStrong` and `Geometry.TranslationLatticeRecovery` supply SS-48, Bieberbach's first theorem in dimension two: for a subgroup of plane motions acting properly discontinuously and cocompactly, the point group is finite (`MotionSubgroup.pointGroup_finite`), the pure translations have finite index, and the translation vectors form a discrete module spanning the plane that is the carrier of a rank-two lattice. The modules are copied unchanged and admitted through `CoelestisImports/Admissions/SS_48.lean`; dimension n > 2 and Bieberbach's second and third theorems are not covered.

Directions 44–54 index further vendored results: SS-08 (Lagrange–Gauss reduced basis of a planar lattice, existence only) and
SS-02.21 (planar point-group restriction) from LeanCondensedMatter `Crystal`; SS-09 (the 17 wallpaper classes up to translation- or
motion-type-preserving isomorphism, not affine conjugacy) from wallpaper-groups; EA-17 (Korn's first inequality for C² compactly
supported fields on ℝⁿ), EA-18 (weak stationarity ⇔ Navier–Lamé equations) and EA-19 (Saint-Venant torsion, Prandtl function,
circular and elliptical torques) from lean-mechanics `ContinuumMechanics.Elastostatics`; FL-17 (circular Couette flow), FL-09.3
(normal-shock pressure ratio), DD-14 (Deal–Grove oxidation), MR-16 (Stoner–Wohlfarth astroid, minimality of the switching field
not proved) and MR-17 (Thomas–Fermi screening length) from stoodfast-lean; SM-12.4 (⟨W⟩ ≥ ΔF from a Crooks relation) from
CrooksJarzynskiLean. The stoodfast-lean models take their reduced equations (Couette ODE, Deal–Grove growth law, linear screening)
as definitions.

AM-16.6 and AM-16.7 use the unmodified `Stoodfast.Physics.StatMech.Planck` module from
`stoodfast-lean` (Apache-2.0). They compare spectral radiance with the Rayleigh–Jeans and Wien
approximations at fixed positive temperature. The Wien limit concerns the high-frequency tail.

MR-46.1 selects `Stoodfast.Physics.FermiDirac.seebeck_acoustic_mul_tendsto_atTop` from the unmodified
`Stoodfast.Physics.StatMech.Sommerfeld` module, built through
[`CoelestisImports/Admissions/MR_46.lean`](../CoelestisImports/Admissions/MR_46.lean). For the unnormalised
Fermi–Dirac integrals it proves η(2F_1/F_0 − η) → π²/3 as η → +∞, the degenerate (Mott) limit of the
acoustic-scattering Seebeck combination. The transport model that identifies this combination with the
Seebeck coefficient and the general Mott formula are not formalized. Human scientific review pending.

QF-06.3 records `QFT.weakLocality_of_wightman_pct` from the existing `axiomatic-qft` copy.

QF-160.1 (child of QF-14) selects `QFT.fullEuclid_os_wightman_full_reconstruction_of_linearGrowth`
from the same pinned [axiomatic-qft source](../vendor/axiomatic-qft/PORTING.md).
The theorem assumes the full Euclidean OS axioms and an explicit linear-growth
condition. It gives all-order reconstruction and locality on the stated domains;
agreement on all noncoincident configurations additionally requires eta = ±1.
The unique normalized vacuum variant needs additional assumptions and is not
selected. QF-77 remains a separately developed finite-kernel model; no formal
implication between it and this import is asserted. Human scientific review is pending.
This converse uses the stronger zero-momentum spectrum condition. The companion equivalence
combines this implication with the forward direction and is not counted a second time.

OR-07.2 and OR-07.3 index the existing `stereolib` public aromatic tetrahedral analysis
under certified Kekulé realizations. These results concern emitted assignments and their
invariance. General CIP completeness and independent validation against IUPAC remain open.

## lean_dft

- Repository: https://github.com/hyllios/lean_dft, Apache-2.0. Pinned commit
  `407549a12ba3e35ee5228f88227db08cdcec80d0` (2026-12-10). It contains no `sorry` (checked by grep).
- Vendored in `vendor/lean_dft/`, ported to v4.37.0-rc2. lean_dft pins Physlib `7d983883`; Atlas
  vendors Physlib master `b320f771` (2026-12-20) in `vendor/physlib/` instead, so lean_dft carries
  adaptations to the newer Physlib API. Changed files: 38 lean_dft + 50 Physlib, each listed in
  the two `PORTING.md` files.
- Research-level many-body theory and DFT, in three layers (ForMathlib ← QM ← DFT):
  - Fock space, Slater states, 1- and 2-RDMs, natural orbitals, Coleman N-representability,
    Klyachko constraints, Hartree–Fock, Koopmans, Bach–Lieb–Loss–Solovej (no unfilled shells);
  - lattice Hohenberg–Kohn, Kohn–Sham, Lieb duality, Janak, fractional particle number, RDMFT,
    TDDFT, continuum DFT on the line and the torus;
  - Lieb's theorem for the Hubbard model, the Marshall sign rule, HVZ, Kato, angular momentum
    (Clebsch–Gordan, 3j/6j/9j), Schmidt decomposition, Gibbs variational principle.
- `from = ["lean_dft:<Module.Path>"]` names a module or a directory; the checker verifies it under
  `vendor/lean_dft/`.

- `QM.Finite.Qubit` adds single-qubit Bloch identities to QM-01. `QM.Finite.Gibbs` adds the finite quantum ensemble and normalized ground-projector limit to SM-01 alongside the existing FormalChem results.
- QA-01 also uses three PhyslibAlpha modules under `ProbabilisticTheory`: `StarAlgebra.StateUncertainty`, `HilbertSpace.State.VectorUncertainty` and `HilbertSpace.State.DensityUncertainty`. The density formulas use the algebraic trace of the underlying linear map.
- QM-01 uses `QM.Finite.States` for finite-dimensional expectations, variances and pure-state decompositions. The Born weights sum to one in an orthonormal eigenbasis. Their interpretation as measurement probabilities remains a postulate.
- The finite-mode Lieb principle in `QM.ManyBody.HartreeFock` is indexed once at MF-02.1 and referenced by MF-08. The commutator and occupied–virtual block results in `QM.ManyBody.HartreeFockAufbau` assume global minimization (MF-02.8, MF-04.1). MF-09.1 gives non-strict ordering only.
- QM-18 (Temple and Kato–Temple, `QM.Finite.Galerkin.Residual`), MB-18 (η-pairing ODLRO, `QM.ManyBody.EtaPairing`), CR-13 (ring-CCD equals the RPA plasmon formula, `QM.ManyBody.Response.RingRiccati`), DF-18 (Harriman N-representability on the interval and the ring) and DF-08.3–DF-08.9 (exchange and correlation scaling, `DFT.Continuum.General.CoordinateScaling`) index existing lean_dft theorems. QM-17 (Courant–Fischer) uses PhyslibAlpha `Mathematics.TauCeti.Analysis.InnerProductSpace.CourantFischer`.
- CD-54 indexes the Fukui–Hatsugai–Suzuki lattice Chern number of `QM.Finite.Topology.LatticeChern` (integrality, gauge invariance, dependence only on the occupied projectors); CD-53 builds the finite-grid TKNN statement on it. MB-31 indexes the Slater–Condon rules of `QM.ManyBody.Wavefunction.SlaterCondon`; MB-32 uses them to discharge the matrix-element hypotheses of CR-04.
- QM-19.1 uses `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_nuclear` from the vendored `lean_dft` module `QM.Schrodinger.Kato.Theorem`. For each real or imaginary component of an eigenfunction of the closed clamped-nucleus molecular Coulomb Hamiltonian, the spherical average of its continuous representative has right derivative `-Z_k ψ̃(X)` at an isolated electron–nucleus coalescence, in Hartree atomic units.
- VR-10 (Pöschl–Teller potential) uses Physlib `QuantumMechanics.PoschlTeller.Scattering`, now imported by `CoelestisImports.lean`: scattering states as generalized eigenvectors and reflectionlessness for integer depth parameter. The bound states are an upstream TODO and are not covered.
- Directions 32–40 use further Physlib and PhyslibAlpha modules, all now imported by `CoelestisImports.lean`: CM-17 (simple pendulum), CM-18 (damped oscillator), CM-19 (Hohmann transfer and its two-impulse optimality), CM-20 (Norton's dome), CM-21 (Souriau moment map and Galilean mass cocycle), CM-22 (central-force Liouville integrability), EL-16 (Kirchhoff propagator and strong Huygens principle), QA-17 (Weyl's essential-spectrum theorem), QA-18 (Nelson's analytic vectors), QF-17 (Klein–Gordon Green operators), QF-18 (QED Lagrangian invariance), QF-19 (pure U(1) anomaly equations), PP-15 (two-Higgs-doublet Gram vectors and stability) and AM-16 (Planck and Rayleigh–Jeans), plus new propositions on EL-05, EL-06, SR-01, PP-12 and AM-02. PhyslibAlpha `GaugeTheory.LocalField.JetRep` and `BeyondTheStandardModel.TwoHDM.Invariants` do not build on v4.37.0-rc2, so the Standard Model Lagrangian invariants and the 2HDM polynomial-invariant result are not indexed.

## AxQMLib

- The Apache-2.0 [detuned two-level block](https://github.com/Axiomatic-AI/AxQMLib/blob/1bc3602193961227cad4f5fd3ae794fb584c05b6/AxQM/Concrete/DetunedRabiAbsorption.lean) and its two helper modules come from the same pinned commit as the AxQMLib postulate and majorization subset. All three files build unchanged with Lean v4.37.0-rc2. See [PORTING.md](../vendor/AxQMLib/PORTING.md).
- AM-09.1 gives the transition probability as one minus the survival probability of a fixed two-level block. AM-09.2 gives the survival amplitude. Both require nonzero generalized Rabi frequency and start from a constant Hamiltonian with real coupling.
- QI-07.1 and QI-07.2 take Lieb's concavity theorem from `ToMathlib.Analysis.InnerProductSpace.LiebConcavityTrace`, already built in the AxQMToMathlib subset: joint concavity of Re Tr(K† A^q K B^r) on positive semidefinite operators over the whole simplex q, r ≥ 0, q + r ≤ 1, for any K.
- QI-19.1 and QI-19.2 take joint convexity of the quantum relative entropy from `ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy`, also in the AxQMToMathlib subset: D(rho||sigma) = Re Tr rho(log rho - log sigma) is jointly convex on strictly positive (full-rank) operators, for two terms on EuclideanSpace and for finite convex combinations on any finite-dimensional complex inner product space.
- QI-123 uses partial-trace monotonicity of the relative entropy, D(Tr_F ρ‖Tr_F σ) ≤ D(ρ‖σ) under the support condition, from `ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone`. That module and three helpers (`DepolarizingTwirl`, `DepolarizingPartialTrace`, `QuantumRelativeEntropyConvexNonfaithful`) are included in the `AxQMToMathlib` build globs at the same pinned commit. See [PORTING.md](../vendor/AxQMLib/PORTING.md).
- Fannes' inequality (Nielsen & Chuang Theorem 11.6, eqs. 11.44 and 11.45), `AxQM.State.abs_vonNeumannEntropy_sub_le_fannes` and `_weak` in `AxQM.NC.Ch11.Theorem11_6`, is vendored unchanged from the same pinned commit with five helper modules (`AxQM.Postulates.API.Fannes`, `AxQM.Postulates.API.TraceDistance`, and `EigenvalueMonotone`, `MirskyInequality`, `PosNegPart` under `ToMathlib.Analysis.InnerProductSpace`; 849 lines). The vendored AxQMLib subset now has 120 files (29 under `AxQM/`, 91 under `ToMathlib/`). Catalogued as QI-142.1 (eq. 11.44) and QI-142.2 (eq. 11.45). The helper `IsSelfAdjoint.sum_abs_eigenvalues_sub_le_traceNorm` in `ToMathlib.Analysis.InnerProductSpace.MirskyInequality` (Mirsky's inequality in the trace norm, N&C eq. 11.46) is catalogued as QM-31.1. See [PORTING.md](../vendor/AxQMLib/PORTING.md).

## Candidates not yet imported

Every other library found by the census is listed once in [`libraries.md`](generated/libraries.md), with its licence,
pin, directions, priority tier and import plan (generated from `census/libraries.toml`). Several aggregators
(DeepMind formal-papers, LeanPool) contain AI-written "megatheorem" axioms, and some repositories claim very
large results without independent review: audit axioms and statements before depending on any of them.

## FormalChem

- Repository: https://github.com/FormalChem/FormalChem, Apache-2.0.
- Upstream commit `6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d` (2026-12-12), vendored in `vendor/FormalChem/`
  under upstream library names (`ChemPaperLib`, `Papers`, `Conjectures`, `ComparatorChallenges`,
  `GACPersistence`), so `import ChemPaperLib.Kinetics.MassAction` works as upstream.
- `from = ["FormalChem:<id>"]` names an entry of its registry (`vendor/FormalChem/formalization.yaml`,
  which the checker reads by default). Its "proved" entries now build here with no `sorry`; several
  conjecture entries are conditional, so read their hypotheses before depending on them.

All 102 registry entries except `CORE-META-01` (its own metadata) are mapped to catalogued directions;
`python3 scripts/check_catalog.py --formalchem <path>/formalization.yaml` checks this. The areas below
were first outside the theoretical-chemistry directions; they now sit in phases 2 and 4:

| Area | FormalChem entries |
|---|---|
| Electrochemistry | M1-A1, M1-ButlerVolmer, M4-A4, M4-W3-TafelKinetics, Electrochemistry-TafelIdentifiability, CMP-NernstPlanckEquilibrium |
| Surfaces and adsorption | M1-A2, M1-Simplex, M4-W1-LangmuirIsotherm, M4-W3-CompetitiveLangmuir |
| Polymers and soft matter | M3-StepGrowth, M3-FloryHuggins, CMP-FloryHugginsSpinodal, CONJ-SquareLatticeSAW, M4-W1-StokesEinstein, M4-W2-SedimentationEquilibrium |
| Solid state | M3-Crystallography, M3-BandTheory, M4-W2-CrystalPacking |
| Photophysics | M3-Photophysics |
| Biochemistry / metabolic networks | M2-FluxCone, M2-FBA, M4-W3-TwoStateProteinFolding |
| Analytical chemistry | M3-AcidBase, M3-BeerLambert, M3-Chromatography, M4-W1-SolubilityProductPrecipitation, M4-W3-UncertaintyPropagation |
| Chemical engineering | M3-Reactors, M3-Transport, M3-Separations, M4-W1-HeatExchangerLMTD, M4-W3-HagenPoiseuille |
| Environmental, nuclear | M3-AquaticAndPourbaix, M3-AtmosphericAndBoxModels, M3-IsotopeAndStability, M4-W2-RadiocarbonDating, M4-W2-IsotopeMixing |
| Infrastructure / general math | CORE-META-01, CORE-FOUND-01, M2-Farkas, M1-Flow, M1-GAC-Comparator, M4-W2-LogisticGrowth |

### CP-23 · Finite spin crossings

[IsingMatchingCoexistence](../vendor/IsingMatchingCoexistence/PORTING.md)
supplies an exhaustive 3×3 triangular spin crossing check and a separate
finite integer-weight identity conditional on event duality and two symmetries.
No infinite-cluster claim or construction of a Gibbs measure is imported.

### AM-31 · Photon counting

[EnglundPhysics](../vendor/EnglundPhysics/PORTING.md) supplies the bound on
a detector interval containing at least two photons under the assumed Poisson
count law. It does not validate a particular detector or derive that law.

## Repeatable import workflow

[Python admission guide](../scripts/survey/ADMISSION.md)
covers pinned source inspection, staging, Lean verification, and explicit application.
The sections below record each batch by catalogue ID and upstream library: the selection
rationale, dependencies, porting edits and scientific scope.

### FL-26 · BlasiusWeyl

[Blasius-Weyl](https://github.com/Schaffarczyk/Blasius-Weyl/tree/3d8b55c343d6df81d4e15258c4d5eb350cc3b5c0), Apache-2.0, upstream v4.35.0. Ported dependencies are listed below.

On η ≥ 0, f(0) = f′(0) = 0 and f′ tends to 1. Uses the coefficient-one convention. This does not derive the similarity equation from the fluid equations in FL-23.

### BC-13 · Chemlib

[chemlib](https://github.com/FormalChem/chemlib/tree/14ec01bb5e322121c1671fba437dd61574e745ad), Apache-2.0, upstream v4.36.0. Ported dependencies are listed below.

In a finite binding model, n times the change in log median X activity equals the negative integral of the difference in mean Y uptake (X count n minus X count 0) over log Y activity. Both sectors must have positive support. The theorem does not assume n is the largest X count.

### EA-26 · LeanPF

[Lean-PF](https://github.com/dazhizhao/Lean-PF/tree/67b22c42891c752ca4025d8f53c72403155008f6), Apache-2.0, upstream v4.36.0. Ported dependencies are listed below.

The result excludes a one-sided local minimum along the specified admissible cosine perturbation for a Band state under dead loading. This is a pathwise instability statement in the one-dimensional phase-field model, not a general theorem that every Band state is unstable under arbitrary perturbations; it does not prove convergence to a crack or a Griffith limit.

### CD-26 · HubbardMoments

[hubbard-spectral-moments](https://github.com/zhineos/hubbard-spectral-moments/tree/68828a3248f465cd00a88ca6c12a0bf187cb0549), Apache-2.0, upstream v4.35.0. Ported dependencies are listed below.

Spin-1/2 fermions with no double occupancy, fixed up/down populations, uniform real hopping t and zero Peierls phases. The fourth moment is the normalized finite configuration-block trace Tr(H_B^4)/|B|. Covers L=3 or L>=5 with total occupation <=L^2, plus a separate L=4 formula and seven exact table values. This is the projected infinite-U hopping model; no finite-U Hubbard spectrum, thermodynamic limit, or ground-state theorem is asserted. Human scientific review remains pending.

### KN-15 · ZeroOneCRNT

[zero-one-crnt-3species](https://github.com/chanhopk/zero-one-crnt-3species/tree/b8a243ac46ff2744e480cd77500ff9a87a63386d), MIT, upstream v4.36.0. Ported dependencies are listed below.

For the specific cone42M7 mass-action system with rate list (1,1,3,9,12,1,1), two of the four positive steady states have all Jacobian eigenvalues in the open left half-plane. No claim is made about basins of attraction or other rate choices.

### EA-27 · LatticeFracture

[multiscale-fracture-lean](https://github.com/lamm-mit/multiscale-fracture-lean/tree/620cd4c8a4c17d8c5655245f9589348d86e3f05c), Apache-2.0, upstream v4.36.0. Ported dependencies are listed below.

One-dimensional harmonic bar bonded to a rigid substrate ahead of the tip, with Hellan's prescribed steady unloading field, stress E epsilon and energy density E epsilon^2/2. Under c>0, E=ρ c^2, G0=E ε₀^2/2>0 and Γ>0, a speed 0≤v<c satisfying the tip energy criterion exists exactly when Γ≤G0, and equals c(G0-Γ)/(G0+Γ). Equality gives v=0, so the threshold includes the stationary boundary case. This imports the actual continuum-bar declaration, not Main's atomistic chain parameter specialization. Distinct from EA-06's static infinite-plate Griffith energy and EA-26's phase-field instability. No discrete-chain admissibility, bond-snapping derivation, general fracture dynamics or multidimensional claim. Human scientific review remains pending.

### CD-27 · FermionicLean

[FermionicLean](https://github.com/etjoa002/FermionicLean/tree/f2a5c8696de6d20167e190b46fe94c6e45011427), Apache-2.0, upstream v4.35.0-rc3. Ported dependencies are listed below.

Finite periodic chain of N nonzero sites, one fermionic mode per site, with cyclic finRotate coupling and H = quadHam (-kitaevCov N) = (i/2) sum_i c_{x_{i+1}} c_{y_i}. Ground-state energy -N/2 and orthogonal-density energy at least -N/2+1, attained. Unlike CD-16 this is a periodic many-body unit-gap result, not open-chain endpoint Majorana zero modes. Human scientific review pending.

Proof-only compatibility changes for Lean 4.37.0-rc2 by GPT-6.1 Sol medium. The two selected statements and their proofs in Chain/KitaevGap.lean are unchanged. The library uses a local heartbeat budget of 800000.

- `FermionicLean/Chain/Fourier.lean` — Use explicit scalar congrArg for homogeneousCovariance_translation and typed congrArg₂ for momentumCovariance_neg to avoid expensive matrix reduction.
- `FermionicLean/Fock/Gate.lean` — Expand Function.swap in the final simplification of covariance_gate_occ10.
- `FermionicLean/Fock/GaussianMap.lean` — In recursion_contractRaw, use explicit congrArg for the sum and expand Matrix.vecMul_apply before the symmetry step to avoid reduction timeouts.
- `FermionicLean/Contraction/Bond.lean` — Expand Function.swap in the final simplification of teleportInput_eq_submatrix.

### QI-06 · LocalityLean

[LocalityLean](https://github.com/etjoa002/LocalityLean/tree/b8018ce318932dd554d3946a0e4662186a8fd403), Apache-2.0, upstream v4.35.0-rc3. Proof-only edits by GPT-6 Luna high. In LocalityLean/Core/Bound.lean, use fun_prop in continuous_truncBound to avoid a continuity elaboration mismatch. In LocalityLean/Core/Reverse.lean, make scalar negation explicit in neg_evolve. The selected cone theorem is unchanged.

For finite qudit sites and a finite Hermitian interaction family, the cone bound uses bounded geometry (degree, strength, support size and diameter), a separating step count r ≥ 1 and nonnegative time. The exponential parameter μ is real; μ > 0 gives spatial decay. The result is a finite-system bound, not a thermodynamic-limit theorem or a sharp group velocity.

Unchanged dependency of QI-06, from [LocalAlgebrasLean](https://github.com/etjoa002/LocalAlgebrasLean/tree/060af367814fd7fb05da03322e24890868e26178) under Apache-2.0. Only the following modules are included: LocalAlgebrasLean.Region.Basic, LocalAlgebrasLean.Lattice.Basic, LocalAlgebrasLean.Net.Basic, LocalAlgebrasLean.Qudit.Config. No porting changes.

Unchanged dependency of QI-06, from [LinearAQFT](https://github.com/etjoa002/LinearAQFT/tree/36540a74b0da66efe381d2637e77308cdc3374b8) under Apache-2.0. Only the following modules are included: LinearAQFT.Causal.Basic, LinearAQFT.Net.Basic. No porting changes.

### EA-25 · LeanSolid

[LeanSolid](https://github.com/AI4Solid/LeanSolid/tree/efff140a1685327e0e160a9e72dc2e30692720c3), Apache-2.0, upstream v4.36.0. Compatibility changes are listed below.

Bounded open C1 graph bodies in dimension m+1: constructs the geometric trace and derives the full weak equations from Cauchy states, then proves reciprocal total body and surface work with essentially bounded major-symmetric stiffness. Includes the supplied-trace weak precursor separately. No positive definiteness, displacement existence or uniqueness is asserted. Human scientific review pending.

[PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5667695a5658fd715b2b0066e961f33fe056b258) at `5667695a5658fd715b2b0066e961f33fe056b258`, Apache-2.0. The 203 selected modules support EA-25 and FL-22. FL-22 adds the Cole–Hopf theorem and its two required modules, unchanged from upstream. The 42 modules excepted in NOTICE are excluded. Compatibility ports by GPT-6.1 Sol medium.

- `PDE/Spaces/Sobolev/Approximation/Mollification/SobolevApproximation/Truncation.lean` — replace two direct uses of MemLp as a seminorm inequality by MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/LocalizedPullback.lean` — convert finite-exponent bounds via memLp_iff_eLpNorm_of_ne_zero (Fact 1≤p) and the top-exponent bound via memLp_exponent_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/PullbackBounds.lean` — upstream uses the old MemLp definition as an eLpNorm bound. Use memLp_iff_eLpNorm_of_isFiniteMeasure on the compact-restricted finite volume, preserving the permitted p=0 case; statement unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Slicing/FirstOrder.lean` — convert the L1 mollification seminorm bound with memLp_iff_eLpNorm_of_ne_zero and use MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Inequalities/Sobolev/FirstOrder/Global.lean` — use MemLp.eLpNorm_lt_top for derivative norm bounds. Add explicit p'≠0 hypothesis to internal general memLp_pStar_of_sobolevSpace, because Lean 4.37 MemLp at exponent zero requires finite support measure whereas the old norm condition did not. Its unique internal caller uses pStar under p<n and derives pStar≠0 from one_le_pStar, so exported embedding consumers and both selected Betti statements are unchanged. Convert finite norm result with memLp_iff_eLpNorm_of_ne_zero. GPT-6.1 Sol medium.

[PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/31093401370ba22116568624ad96f6999631386e) at `31093401370ba22116568624ad96f6999631386e` (2026-12-21 extension), Apache-2.0. Adds 58 modules for the CE-10 weak spectral theory (`PDE.Elliptic.Variational.WeakSpectrum`, `DirichletSpectrum`) and the FL-20 interval sine completeness and heat flow (`PDE.Analysis.Fourier.SineSeries.IntervalL2`, `PDE.Parabolic.Heat.Spectral.L2Cauchy`, `IntervalCauchy`); the 152 older dependencies stay at `5667695a`. No catalogue entry is registered yet. Compatibility ports by Claude Opus 5.5 medium, statements unchanged:

- `PDE/Analysis/Integration/DerivativeEnergy.lean` — drop the `CAS.IntegrationTactic` import (absent from the vendored SymLean pin) and replace its seven `cas` calls with Mathlib proofs. Claude Opus 5.5 medium.
- `PDE/Parabolic/Heat/Spectral/HilbertEvolution.lean` — `NNReal.coe_nonneg` for `val_nonneg`, `lp.coeFn_sub` for `FunLike.coe_sub`. Claude Opus 5.5 medium.
- `PDE/Spaces/Sobolev/Inequalities/Poincare/BoundedDomain.lean` — `pow_le_pow_left₀ zero_le` for `pow_le_pow_left` on `ℝ≥0∞`. Claude Opus 5.5 medium.

[SymLean](https://github.com/lean-dojo/SymLean/tree/27d1ee4cf3ecfca6255ab19679a7850be10caa10) at `27d1ee4cf3ecfca6255ab19679a7850be10caa10`, Apache-2.0. Only the 101 dependency modules needed by EA-25 are included. No website fonts or CASOracle files are included. No source edits.

### KN-16 · EnzymeOccupancy

[enzyme-occupancy-stability](https://github.com/chanhopk/enzyme-occupancy-stability/tree/900dd38544360695346a078bd8723db372c3df31), MIT, upstream v4.36.0. Upstream files unchanged; no porting edits (see its PORTING.md).

Selected finite reaction-network result only. No experimental or independent human scientific review.

### KN-17 · BranchingConvergence

[branching-threshold-convergence](https://github.com/chanhopk/branching-threshold-convergence/tree/22ea76119cb5a0e83ca738964338c49061cdb9a8), MIT, upstream v4.36.0. Upstream files unchanged; no porting edits (see its PORTING.md).

Selected finite reaction-network result only. No experimental or independent human scientific review.

### KN-18 · FormalChemLab

[FormalChemLab](https://github.com/FormalChem/FormalChemLab/tree/5b95f3899c3a30fd6c370956a37bf3537efeb80d), Apache-2.0, upstream v4.36.0. Upstream files unchanged; no porting edits (see its PORTING.md).

Deterministic endpoint enclosures for the Arrhenius formula under a positive lower prefactor bound, a positive gas constant, a positive lower temperature bound and a nonnegative lower activation-energy bound. Does not validate the Arrhenius model or experimental uncertainty calibration.

### EA-28 · FilamentFracture

[filament-fracture-lean](https://github.com/dicipler-pixel/filament-fracture-lean/tree/3816c66ad6296a182fe3a1e9657d5f3bcc6c593d), MIT, upstream v4.34.1. Upstream files unchanged; no porting edits (see its PORTING.md).

Algebra of the explicitly specified five-dimensional K5 matrix and its embedded two-dimensional Jordan block. For b>0 and m>=0 the explicitly defined gain has transient growth iff m>2b. The five-dimensional matrix is posited; its derivation from fracture equations, material calibration, physical interface variables and actual crack onset are not established by this module. This entry covers the specified finite matrix model only. Human scientific review pending; do not interpret as a general filament fracture theorem.

### DF-23 · FormalChemPDE

[FormalChem-PDE](https://github.com/FormalChem/FormalChem-PDE/tree/7941ca941d623989218f189f45ff6bb39ef2216d), Apache-2.0, upstream v4.36.0. Compatibility changes are listed below.

For two normalized ground states of continuum many-body forms with the same nonnegative coupling, bounds the potential difference modulo constants by a dual density difference in state-dependent seminorms. The constant depends on the potential decompositions and energies. Ground-state existence is assumed. Without a separation hypothesis such as unique continuation, the estimate alone does not identify the potential up to a constant. This is not a uniform inverse bound in the usual density norm.

- `FormalChemPDE/ManyBody/Antisymmetric.lean` — Factor the signed-average identity through an arbitrary submodule before specializing to the Sobolev graph, and supply the scalar field and ambient space explicitly to Submodule.innerProductSpace. This avoids a reduction timeout and an instance inference error. GPT-6.2 Sol medium.
- `FormalChemPDE/ManyBody/SobolevL6.lean` — Adapt five uses of MemLp and real powers to Mathlib 4.37 with explicit nonzero and finiteness hypotheses. GPT-6.1 Sol high.
- `FormalChemPDE/Coulomb/ManyBodyHamiltonian.lean` — Specify the kinetic form’s spaces, make continuity of dual addition available locally and evaluate the same operator norm through a generic private helper. Increase elaboration and instance budgets and relax tactic transparency in this module. GPT-6.1 Sol high and the main Codex session collaborated on this port. The latter’s model is unconfirmed.

### QI-31 · NonlocalMagic

[nonlocal-magic-spectral-frontier](https://github.com/0thernes/nonlocal-magic-spectral-frontier/tree/90941a104870f470fd8c8d850681605548191cd4), Apache-2.0, upstream v4.35.0. Proof-only compatibility port.

Selected algebraic nondegeneracy result for the cubic phase used in a two-qudit magic-state construction; no quantum-state normalization, entropy extremality, Gauss-sum formula, or maximality conclusion is imported. Scientific human review pending. Source root lean/ needs upstream_path integration before unchanged admission.

### QI-32 · QPRigidity

[quantum-phasespace-rigidity](https://github.com/0thernes/quantum-phasespace-rigidity/tree/c12d112bce9e049ae0ddebcb70cd364241a62f61), Apache-2.0, upstream v4.35.0. Proof-only compatibility port.

Only the explicit combinatorial IsAMEGraph condition for Z_d-weighted four-vertex graphs (canonical graph states) is selected; its link to Hilbert-space AME states is not formalised. No claim about all quantum states or arbitrary stabilizer subgroups. Scientific human review pending. Pinned LICENSE contains Apache 2.0 text but GitHub licence classifier reports NOASSERTION; admit.py cannot accept without manual licence review. Source root is lean/.

### EL-30 · QuantumCircuits

[lean-quantum-circuits](https://github.com/2003230/lean-quantum-circuits/tree/5e5cb88dcdf15bbffcd825859a9eee184800ebc3), Apache-2.0, upstream v4.33.1. Proof-only compatibility port.

Finite real node-flux model with capacitance C positive definite and inverse-inductance K positive semidefinite. Complete C-orthonormal modes diagonalize the quadratic classical Hamiltonian; for a positive-definite internal block the Schur complement attains the minimum inductive energy. No quantum canonical-commutation construction, nonlinear Josephson dynamics, dissipation or experimental validation. Upstream sources unchanged; human scientific review pending.

Proof-only port by GPT-6.1 Sol medium. In LCNetwork.lean, two uses of mul_apply were qualified as Matrix.mul_apply for Lean 4.37.0-rc2. Statements unchanged.

### KN-19 · StatisticalKineticResolution

[statistical-kinetic-resolution v1.1.0](https://github.com/xarryzero/statistical-kinetic-resolution/tree/e1d3a0b9eacc7b2ad7474e1935b9733f258e80a2), MIT, upstream Lean v4.19.0. The selected declaration equates infimal distances after any continuous observation map for finite nonnegative rate laws and their compact survival-coordinate counterpart. It assumes strictly positive sampling times and retains a lower bound on the probability mass at the marked atom. The compact endpoint zero represents infinite rate. This release contains other results on statistical resolution and measurement design. KN-19 maps the distance identity. Independent scientific review is pending.

The two-file closure and the upstream licence and attribution notices are under `vendor/StatisticalKineticResolution`. See [porting records](../vendor/StatisticalKineticResolution/PORTING.md) for the Lean compatibility changes.

## Batch source notes

NonlocalMagic and QPRigidity carry Apache-2.0 text in their pinned LICENSE files. GitHub reported NOASSERTION; the file text and SPDX headers were inspected manually. See their vendor LICENSE files. FilamentFracture code is MIT; its prose is CC BY 4.0. See vendor/FilamentFracture/LICENSING.md.

### SM-19 · PhysicsOpen

[physics-open-problems-lean](https://github.com/mucoucah/physics-open-problems-lean/tree/97cf931a734a37540f209cb96783d1746a835d23), Apache-2.0, upstream v4.33.1. One import-path compatibility edit.

E(N) is the infimum over injective N-point configurations in R^3; reduced units epsilon=sigma=1. No crystallization or positive-temperature free-energy limit is proved. Conceptually related to the IM-05 pair potential and MD-10 finite-cluster conjectures. Human scientific review pending.

### QI-33 · FrameBus

[frame-bus](https://github.com/Apsiape/frame-bus/tree/a6ed0d1fcdfdd4f1dfc2afea3dab1c35b63bdc42), MIT, upstream v4.30.0. One import-path compatibility edit.

Four rebits in a fixed pair ordering, with J=[[0,-1],[1,0]] and K2=J⊗J. Includes the normalization-cleared mixture identity, the parity-operator product, and two commutators with the anchor pair character. Matrix identities only; state positivity, operational conversion rates and arbitrary-size catalysis remain outside this selection. Conceptually related to QI-15 (measurement and recovery operators) and QI-16 (resource convertibility). Human scientific review pending.

The v1.0.1 release places the selected module at `lean/FrameBus/Cores.lean`. Atlas maps the upstream `lean/` prefix to `vendor/FrameBus/`. The original root `LICENSE` grants MIT for `lean/` and `verify/` and CC BY 4.0 for `paper/`. This import copies only `lean/FrameBus/Cores.lean` and the original `LICENSE`. The module builds unchanged on Lean v4.37.0-rc2. The four selected declarations use only `propext`, `Classical.choice` and `Quot.sound`.

### IM-13 · AtomsLean

[atoms](https://github.com/protortyp/atoms/tree/9ffacd8dfa9c64cbe61959a6fc6d97b71f992a3a), MIT, upstream v4.36.0. One proof-only compatibility port.

Selected from atoms v1.0.1. Finite particles in real Euclidean three-space with open boundaries and the supplied untruncated 12–6 pair energy. Pairwise distinct positions are required for the one-particle gradient identity. The algebraic force antisymmetry and cancellation identity ranges over all configurations as represented by the Lean definition. The cutoff field does not enter these energy and force definitions. No periodic, numerical, GPU or physical-validation results are claimed. Independent human scientific review is pending.

### QA-21 · quantum-scattering

[quantum-scattering-lean](https://github.com/hkjtsgmc79-boop/quantum-scattering-lean/tree/788952370edac315ecc50179fdbb4b1e1749819e), Apache-2.0, upstream v4.35.0. One import-path compatibility edit.

Constant-mass one-dimensional real-potential transfer formalism. Selected results quantify over a ChannelTransfer with complex alpha, beta and |alpha|²−|beta|²=1; flux-normalized incoming/outgoing amplitudes. They do not themselves establish a transfer representation for every potential, asymptotic scattering, or the whole F2 release. Human scientific review pending.

### SM-20 · LongRange1D

[long-range-1d v1.0.2](https://github.com/MatteoScandi/long-range-1d/tree/17a873f204ee8987b8b9e042aae150b35f22ae66), MIT, upstream Lean v4.36.0-rc1. Explicit dyadic qubit Hamiltonians on intervals [−2ᵏ, 2ᵏ], ξ > 0 and ε < 1. Divergence uses the stated lower bound on |s|. The real and complex norms of the evolved X₀ diverge above the threshold. The bundle gives a finite-volume lower bound for s ≥ 0 and the divergence threshold for the rescaled real interaction. Specific interaction and sequence of volumes. The physical quasi-exponential regime uses 0 < ε < 1. Human scientific review pending.

Proof-only compatibility port. The selection builds on Atlas Lean v4.37.0-rc2 and the selected declarations use only propext, Classical.choice and Quot.sound. See [the porting record](../vendor/LongRange1D/PORTING.md).

### QA-22 · SpinWigner

[su2-wigner-negativity v1.1.0](https://github.com/vexpaer/su2-wigner-negativity/tree/ac94e7985878e2c5e51cca02bc1c9120d0c23161), MIT, upstream Lean v4.36.0. For spin j=N/2 with N≥1, a supplied Stratonovich–Weyl system has a strictly negative Wigner value for each unit pure state. State continuity at each sphere point implies a state-uniform bound for the fixed system. The explicit system witness is for spin 1/2. Human scientific review pending.

Unchanged source. The selection builds on Atlas Lean v4.37.0-rc2 and the selected declarations use only propext, Classical.choice and Quot.sound. See [the porting record](../vendor/SpinWigner/PORTING.md).

### PL-19 · PlasmaLean

[PlasmaLean v4.36.0](https://github.com/siddhartha-gadgil/PlasmaLean/tree/c782c0dd4a54212a1384501bb7d0f2b91a3871b4), Apache-2.0, upstream Lean v4.36.0. Uniform zero-dimensional, equal-temperature 50:50 D-T model. Reactivity is a supplied real function. Assumes positive density, volume and fuel fraction, quasineutral composition, positive confinement time and positive burn coefficient. No auxiliary heating. Does not prove existence, stability or experimental attainability. Human scientific review pending.

Unchanged source. The selection builds on Atlas Lean v4.37.0-rc2 and the selected declarations use only propext, Classical.choice and Quot.sound. See [the porting record](../vendor/PlasmaLean/PORTING.md).

### QI-34 · QuantumStorage

[undecidable-quantum-storage](https://github.com/Apsiape/undecidable-quantum-storage/tree/f3fff60f5a607c58ead1f7d5edbf666a6c7a312a), MIT, upstream v4.35.0. One import-path compatibility edit.

For a finite-dimensional CPTP channel with a k-fold CPTP equal-marginal extension, k > 0, and a CPTP qubit encoder and decoder, entanglement fidelity is bounded above by 1/2 + 1/(2k). Relates conceptually to QI-05 (channels) and QI-12 (no cloning). The lattice memory and undecidability claims are outside this selection. Human scientific review pending.

Release v3.2.0. Atlas maps the upstream `lean/` source prefix to this vendor directory. Only the nine listed Lean modules are selected, unchanged. The upstream RIGHTS.md offers MIT or Apache-2.0 for the Lean code. Atlas uses MIT for these modules and preserves the original rights, notice, and licence texts. The selected declaration uses only the standard three axioms.

### QM-21 · DoubleSlitPhase

[double-slit-phase-geometry](https://github.com/airoman/double-slit-phase-geometry/tree/a4bf3180f3028ed719007e0efcc1904d67d857fe), Apache-2.0, upstream v4.36.0. One import-path compatibility edit.

Path populations are nonnegative and sum to one. With V = 2 gamma sqrt(p1 p2), P = |p1-p2| and gamma in [0,1], V^2 + P^2 <= 1, with equality at gamma = 1. In the prescribed intensity formula gamma = 0 suppresses its cross term. The scalar P is population predictability. Detector distinguishability, a microscopic dephasing model and derivation of the Born rule are outside scope. The coherent intensity extrema already appear in EL-03.4–EL-03.5. The UMST density-matrix candidate has related scope and awaits reconciliation. Human scientific review pending.

Release v1.1.0. Atlas maps the upstream `lean_project/` source prefix to this vendor directory.

- `DoubleSlitPhase/WaveParticleComplementarityEnglert.lean` replaces the removed `Mathlib.Data.Real.Sqrt` import with `Mathlib.Analysis.Real.Sqrt` for Lean v4.37.0-rc2. Fixer GPT-6.1 Sol medium. The selected declarations and proof bodies are unchanged and use only the standard three axioms.

### QI-35 · MaleyOpticalPreparation

[spooky-action-at-a-distance-lean](https://github.com/somamaley-ux/spooky-action-at-a-distance-lean/tree/3b19869f0629d9154be45d2eec27b0942cd78f7e), MIT, upstream v4.28.0. Unchanged files, no porting edits.

Selected unchanged from release v0.9.0. Fixed four-component time-bin and spin model with equal local amplitudes, deterministic early/late emission and spin flip, balanced beam-splitter signs in the calibrated real phase convention, and acceptance of early and late photons in opposite output ports. The unmarked spin density is the singlet projector after removing the stated integer scaling. Two accepted records each have weight 2/16 and give total weight 4/16, with or without the modeled orthogonal emitter marker. Scope limited to this optical preparation model. Human scientific review pending.

### QF-34 · HosomuraFluxTags

[lattice-yang-mills](https://github.com/yoshikazuhosomura-sys/lattice-yang-mills/tree/07bf69758709520bdbc7355f9bf721cc3bdd8897), Apache-2.0, upstream v4.33.1. One proof-only compatibility port.

Real abelian-linearised link and face fields on (ZMod n)^4 for n nonzero. The discrete curl satisfies Bianchi, and six independent uniform face fluxes yield a lower bound on the Bianchi-closed face-space dimension. Selected unchanged from release v1.0.0, with source under lean/ym-flux-network-blocking/. The tag dimension result is a lower bound. The selection covers real linear lattice cochains only. Human scientific review pending.

### KN-20 · DUnstableCores

[palomar-p003-d-unstable-cores](https://github.com/mmislan/palomar-p003-d-unstable-cores/tree/95798cfde0bf77c95f63d211b18c19cb63c9cad8), Apache-2.0, upstream v4.35.0-rc2. One proof-only compatibility port.

A consistent four-species, five-reaction network has positive kernel flux and an independently tunable reactant-supported derivative matrix. Its Jacobian has an eigenvalue with positive real part and no supported child selection is a D-unstable core. This is a parameter-rich model; mass-action realization and Hopf bifurcation are outside scope. Conceptually related to KN-01 reaction kinetics and KN-12 reaction-network stability. Human scientific review pending.

- `proofs/DUnstableCores/SupportedWeightNormalization.lean` uses `Matrix.toBlock p p` in the two auxiliary diagonal-block equalities and removes the deprecated `Matrix.toSquareBlockProp` name from three simplifications for Lean v4.37.0-rc2. Fixer GPT-6.1 Sol medium. The indexed theorem file and statement are unchanged. All 23 selected modules compile with the port, and the indexed theorem uses the standard three axioms.

### PP-26 · A4BFB

[A4-3HDM-BFB](https://github.com/YouhangPan/A4-3HDM-BFB/tree/01fc733632ec557bde1b19a7c2a3e99a37d3af45), MIT, upstream v4.37.0-rc1. Unchanged files, no porting edits.

For three arbitrary complex doublets, the conjunction of the specified real-coupling inequalities (including guarded inequalities and a disjunction) implies nonnegativity of the A4-symmetric quartic potential expressed through cyclic Gram entries. The theorem establishes sufficiency for the quartic form; necessity, quadratic terms and vacuum classification are outside scope. PP-15 covers the distinct two-doublet model. Human scientific review pending.

Release v1.0.0. The fifteen selected Lean files are unchanged. The two manuscript-check modules are taken from `formal/checks/`; the remaining modules are from `formal/A4Proof/`. All fifteen compile under Atlas Lean v4.37.0-rc2, and `A4Manuscript.manuscript_suffices` uses the standard three axioms.

### QI-36 · MVCQuantumCircuits

[mvc-quantum-circuits-lean4](https://github.com/sntntHb/mvc-quantum-circuits-lean4/tree/d0f1c258e4414a0d4a948947bd83031168aeeb97), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected explicit 9x9 gate identities over the upstream pair-of-integers Eisenstein representation EInt. U_q3_3 has U†U=9I, a nonzero off-diagonal Gram entry after dual realignment, and exact left/right Weyl transport identities. Source unchanged and compiled with standard axioms on Atlas Lean 4.37.0-rc2. The complex embedding/normalization U/3 and connection of these exact identities to full circuit dynamics are interpretation steps, not separate imported Lean theorems. No admission of the README's complete classification/refutation claims. The upstream module declares a top-level EInt, so it cannot be imported into the same Lean environment as Mathlib's EInt (Mathlib.Order.WithBotTop). Human scientific review pending.

### QA-23 · SpinWignerPurityBounds

[spin-wigner-purity-bounds](https://github.com/vexpaer/spin-wigner-purity-bounds/tree/c10cb1e1bc72655b78462f358c652e657afd9f21), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v2.0.0. The explicit spin-1 kernel gives purity ≤3/4 for any trace-one Hermitian matrix with everywhere nonnegative Wigner values. The critical depolarized coherent operator attains the bound and falls within the separately proved positivity window. Scope is spin 1 with this fixed kernel. Human scientific review pending.

### QI-37 · QuantumTannerCSS

[quantum-tanner-qldpc-lean](https://github.com/zxcipo753/quantum-tanner-qldpc-lean/tree/733b0c40c2fb215087cc807627f314e560b089ea), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected unchanged from v1.0.0. Binary X and Z check spaces on a finite ground set obey the CSS orthogonality condition. The logical quotient dimension is length minus the dimensions of the two check spaces, equivalently length minus the check-matrix ranks. This selection covers the CSS algebra, with Tanner distance, expansion and asymptotic parameters outside its scope. Human scientific review pending.

### NE-22 · BoltzmannGaussian

[boltzmann-gaussian-lean](https://github.com/xigxmmbc/boltzmann-gaussian-lean/tree/66724b8cf4309b88268433d360937f062f27c16b), Apache-2.0, upstream v4.32.0. One proof-only Mathlib port. See the vendored PORTING.md.

Selected from v0.1.0 with one Mathlib proof API compatibility edit. For a supplied cutoff mild solution at the prepared datum and a time in its lifespan, a strict characteristic lower gap against the target together with continuity of both representatives obstructs an almost-everywhere upper envelope. The result also gives a positive-measure neighborhood and an essential-supremum lower bound. Existence of the solution and the strict characteristic gap are hypotheses. Human scientific review pending.

### QA-24 · CSDDamping

[csd-lean4](https://github.com/zblore/csd-lean4/tree/b958212a9c0a24d51d1e02753477ed8f9d6437e5), Apache-2.0, upstream v4.33.0. Unchanged files, no porting edits.

Selected unchanged from v1.5.0-c2-support. For an explicit 2×2 complex matrix map, population decays with exp(−γt) and off-diagonal coherence with exp(−γt/2). The selected results prove trace preservation, composition, and the positive-rate limits of the excited and one off-diagonal entry. QA-62 supplies the other two entrywise limits for the same map, giving relaxation to the ground-state projector scaled by the input trace. QA-36 provides a normalized Kraus representation in its stated rate-time range. This covers the explicit map in QA-24. An abstract complete-positivity interface and the GKSL generator theorem remain outside this scope. Human scientific review pending.

### GR-28 · FieldEquations

[FieldEquations-Lean](https://github.com/Kurokawa-rijio/FieldEquations-Lean/tree/c888322e2af5dbc72b43be39261b3b46d26ce14f), release v1.0.0, MIT, upstream v4.15.0.
The [selected sources](../vendor/FieldEquations/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2.
The selected declarations use only propext, Classical.choice and Quot.sound.

Finite index set, characteristic-zero field, ℤ-derivation, supplied coefficient chain rule and velocity derivative identity. The defined Euler–Lagrange expression at each coordinate equals the sum of metric times acceleration and the first-kind Christoffel quadratic in velocities. The metric energy variation on a manifold and its geometric hypotheses, including symmetry and nondegeneracy, lie outside this identity. Human scientific review pending.

### QI-38 · QECLean

[QECLean](https://github.com/QECLean/QECLean/tree/47876ae4e0e204e850ae30993d12a3c22c6e4511), release v0.2.0, Apache-2.0, upstream v4.36.0-rc2.
The [selected sources](../vendor/QECLean/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2.
The selected declarations use only propext, Classical.choice and Quot.sound.

Explicit complex 2 × 2 Pauli matrices. XY = iZ. YX = −iZ. CNOT sends |10⟩ to |11⟩. The declaration specifies this input ket. Code parameters and stabilizer-code theorems are outside the selection. Human scientific review pending.

### TH-24 · ThermalizingUnitaries

[IQOQI-Conjecture](https://github.com/anshM123/IQOQI-Conjecture/tree/b23f6a651c3e20e5fd00d4dd0d0c6c7514eb676a), release v1.0.0, MIT, upstream v4.33.1.
The [selected sources](../vendor/ThermalizingUnitaries/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2.
The selected declarations use only propext, Classical.choice and Quot.sound.

Antitone finite probability vector p with nonnegative entries summing to one and an index k in its domain. There exists a real orthogonal matrix whose conjugation of diag(p ⊗ p) has both partial traces equal to diag(vₖ(p)). The first k+1 entries of vₖ(p) are their common average and the tail equals that of p. Full thermalizing-unitary reachability and Hamiltonians, temperatures or energy-conservation constraints are outside the selection. Human scientific review pending.

### QF-35 · KleinGordonC19Spectral

[LeanKleinGordonDerivation](https://github.com/gpartin/LeanKleinGordonDerivation/tree/78a9d00384fa2c3a601a15416bdefb82ebc98084), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v0.14.0-research under the MIT option, with the dual-license notices retained. For a fixed real three-dimensional wavevector and a specified dependent time-step schedule, the squared frequency readout subtracts the rest-energy square, divides by the lattice spacing squared, then adds back the rest-energy square. The limit is 361+12|k|² and the signed square-root readout has the corresponding signed limit. Scope is a particular linearized scalar transverse lattice mode. Human scientific review pending.

### QI-39 · QICLean

[QICLean](https://github.com/LionSR/QICLean/tree/3dd75e7331b4fd7d5473d3ab213692556afd15a6), release v4.37.0-rc2, Apache-2.0.
[Selected files](../vendor/QICLean/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2. Two modules supply the Weyl twirl proof. Twenty further QICLean modules at the same pin supply the TNLean product-state dependency closure.

For positive d and a supplied primitive d-th root, the uniform average of d² Weyl conjugations sends any complex d-by-d matrix M to trace(M)/d times the identity. In particular a trace-one density matrix maps to the maximally mixed state. Human scientific review pending.

### QI-40 · TNLean

[TNLean](https://github.com/LionSR/TNLean/tree/126585b1865ccc663a41637bc78100e60030497f), release v4.37.0-rc2, Apache-2.0.
[Selected files](../vendor/TNLean/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2. The six TNLean modules use the QICLean modules pinned at 3dd75e7331b4fd7d5473d3ab213692556afd15a6. The upstream LICENSES/openai-math-Apache-2.0.txt is retained.

Finite chain length and finite local dimension with arbitrary site-dependent complex amplitudes. One-by-one matrices and trivial boundary vectors reproduce the tensor-product coefficient for each configuration. The algebraic identity needs no normalization. Normalized local vectors give a normalized product state. Human scientific review pending.

### QA-13 · QICLean

[QICLean](https://github.com/LionSR/QICLean/tree/3dd75e7331b4fd7d5473d3ab213692556afd15a6), release v4.37.0-rc2, Apache-2.0.
[Selected files](../vendor/QICLean/PORTING.md) compile unchanged on Atlas Lean v4.37.0-rc2. The closure of `QICLean.Channel.Semigroup.KossakowskiForm` adds twenty-eight modules at the same pin and reuses eight QICLean modules that were already vendored. [`CoelestisImports/Admissions/QA_13.lean`](../CoelestisImports/Admissions/QA_13.lean) builds it.

Imported unchanged from QICLean (Wolf, Theorem 7.1). Finite dimension D with complex D×D matrices. A complex-linear map L on matrices is a GKSL generator when exp(tL) is a quantum channel for every t ≥ 0. Here a channel is trace-preserving and has a finite Kraus decomposition, which is the upstream definition of complete positivity. L is a GKSL generator iff L(ρ) = i[ρ,H] + Σⱼ (Lⱼ ρ Lⱼ† − ½{Lⱼ†Lⱼ, ρ}) for a Hermitian H and finitely many Lⱼ. Both directions are proved. Equivalently, L is conditionally completely positive (L(ρ) = φ(ρ) − κρ − ρκ† with φ completely positive) and trace-annihilating. The Kossakowski form with a positive semidefinite coefficient matrix is equivalent to the Lindblad form, both for an arbitrary finite family and in a basis of the D²−1 traceless matrices. Not covered: infinite-dimensional or unbounded generators, and Kraus decompositions with infinitely many terms. The amplitude-damping example (AxQMLib) is not mapped. Human scientific review pending.

### SM-21 · RBMMeanField

[RBM_MeanField](https://github.com/Ameow66/RBM_MeanField/tree/0061bc7fcb3aa8f7b602659d1e972dddb976485d), Apache-2.0, upstream v4.36.0. Unchanged files, no porting edits.

Selected from v1.1. In dimension d=n+1 with n≥1, both integrated heat-gradient forces satisfy the stated critical random-batch trajectory error bound. Assumes supplied coupled systems, mild density equations, and bounded initial and uniform-in-time-and-sequence densities. For batch exponent ρ, refresh exponent ν, cutoff exponent β, threshold exponent α and ω=min(1,ρ+ν), the hypotheses include 0<ρ≤1, 0≤ν, 0<β<ω/d and 0<α<(ω−(d−2)β)/2. The hitting probability is bounded eventually by Cγ N^(−γ) for each γ>0. Existence of the coupled systems is an input. Human scientific review pending.

### QI-41 · MK1

[mk1-quantum-kernel](https://github.com/BenFrohman/mk1-quantum-kernel/tree/e048afa57b39e50c55865ab995ace6c7e2136fdd), Apache-2.0, release `v0.1.0`.

The selected module is byte-for-byte upstream.

For any finite sample of vectors in complex Euclidean space, the squared-overlap kernel gives a positive semidefinite Gram matrix. For a family of complex linear isometric equivalences and any reference vector, applying the first map and then the inverse of the second gives a squared return overlap equal to the feature-state kernel. Both probability interpretations take a unit reference vector. The selected declarations cover the kernel and overlap identity. Quantum advantage, specific gate implementations and training guarantees are outside their scope. Human scientific review pending.

### EL-31 · ContactLensOptics

[p01-verified-cl-optics](https://github.com/hamiltoneyeinc/p01-verified-cl-optics/tree/d7bfe371abb99a55f1ff2a13b231154ca6d24f5b), Apache-2.0, release `v1.0.0`.

The release has no toolchain pin. The README describes Lean 4.12.0 for its generated artifact. PowerVector is unchanged. In `OptoFormalCore/TearLens.lean`, remove the redundant `ring` at upstream line 45 in `sam_fap_rule_error_bound` because `field_simp` now closes the goal. The statement is unchanged. Fixer credited to GPT-6.1 Sol medium.

The real double-angle power-vector model gives the residual cylinder for a pure cylindrical correction after axis rotation, including the wrong-sign rotation convention. For the thin tear-lens formula with index 1.336, radii 7.0–8.6 mm and radius difference at most 0.3 mm, the error of the linear SAM–FAP approximation is at most 0.56 D, with an in-domain witness exceeding 0.47 D. These are optical model results. Clinical efficacy, exact ray tracing, vergence transport and FormalGen certificates are outside this selection. Human scientific review pending.

### SS-14 · SSHFiniteWitness

[ssh-entanglement-asymmetry](https://github.com/Wright-Yu/ssh-entanglement-asymmetry/tree/d9fcc7e5ab6f33a2942803117cf22170c8e0063d), MIT, release `v0.2.1`.

The source describes compilation with Lean 4.11 and ships no toolchain pin. Upstream README credits DeepSeek Harness (deepseek-flash). In `SshVerification.lean`, replace all `native_decide` calls with kernel `decide`, restore the removed `List.get!` helper via current `xs[i]!` syntax, and raise the recursion limit and disable the heartbeat limit for kernel reduction of the finite certificates. The scientific statements and input data are unchanged. Fixer credited to GPT-6.1 Sol medium.

Two finite exact instances. The explicitly specified open nine-site SSH Hamiltonian with alternating integer hopping magnitudes 3 and 7 annihilates the supplied nonzero vector, supported on the odd sites. For a five-site product state with local amplitudes 3/5 and 4/5, all 25 two-point Jordan–Wigner expectations and all 5 one-point expectations match the specified rational formulas with integer normalization 25^5. Time evolution, entanglement asymmetry dynamics, arbitrary-chain classification, topological invariants and the thermodynamic limit are outside this selection. Human scientific review pending.

### EL-32 · TearFilmOptics

[p11-tear-bv-stability-odes](https://github.com/hamiltoneyeinc/p11-tear-bv-stability-odes/tree/24c2c3aff69090f9de04638014b111321d7d46a3), Apache-2.0, release `v1.0.0`.

The release ships no toolchain pin. The README describes Lean 4.12. In `OptoFormalWave3/TearFilmWavefront.lean`, update the moved square-root import, apply `ring` only to goals left by `field_simp`, and normalize the same exponential chain-rule proof with `simpa only [Function.comp_def, mul_one, neg_mul]`. Definitions, statements and physical assumptions are unchanged. Fixer credited to GPT-6.1 Sol medium. Upstream attribution to Christopher Hamilton is unchanged.

A linear capillary relaxation model with constant forcing dJ and nonzero relaxation rate k has the exhibited zero-initial-data solution (dJ/k)(1 − exp(−kt)). Positive dJ, k and t give a depth strictly between zero and both dJ t and dJ/k. Separately, for nonnegative RMS optical path difference, positive wavelength and a critical Strehl ratio in (0,1], the defined Maréchal exponential approximation crosses that threshold exactly at the stated RMS bound. Full lubrication PDE derivation, exact wave-optical Strehl and clinical tear-breakup prediction are outside the selection. Human scientific review pending.

### CM-30 · NewtonianLipschitzOptimality

[NewtonianLipschitzOptimality](https://github.com/alexodas/NewtonianLipschitzOptimality/tree/74f12a8510a4b0087b56f2b309e6ad99fbd26420), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected from v1.0.1. For the unit-strength point source in three dimensions, the force uses the Euclidean inverse-square law. Positions and acceleration differences are measured in the Cartesian sup norm. For any two endpoints with sup norm at least one, the best global Lipschitz coefficient is the explicit scalar candidateMaximum. The straight segment between the two endpoints may cross the interior of the unsafe cube. Human scientific review pending.

### QI-42 · WeylMagic

[Weyl–Heisenberg Magic Obstruction Frontier](https://github.com/0thernes/weyl-magic-obstruction-frontier/tree/17f53cb9cee5bf466f89d6fa280752788e21b6db), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected unchanged from release v1.1.2. The two modules build on Atlas Lean v4.37.0-rc2. The upstream third-party notices are retained for attribution, with their separate CC-BY-4.0 licence. No referenced third-party software is in the selected closure. Odd qubit count n ≥ 3. The hypothesized table has entries 0 or ±1 on Pauli labels, a nonzero nonidentity entry, and the squared idempotence equation at nonidentity labels. The right side is the square of the signed sum over commuting nonidentity Pauli factors. No integer table satisfies these three encoding conditions. Deriving the encoding conditions from complex pure states and Pauli expectation values is outside the selected Lean statement. The result imposes no subgroup or equimodularity condition on the table. Not covered: n = 1, where the obstruction fails; the same upstream file proves that an explicit one-qubit table (n1MubSign) satisfies the encoding. Read through Pauli expectation values, a Pauli-covariant fiducial would have this spectrum, so the complex-state version of this obstruction would imply the odd-n case of QI-48.1 (no Pauli-covariant MUB fiducial for n ≥ 3). This entry states only the integer encoding, not complex unit vectors; the predicates differ, so no graph link is recorded. Human scientific review pending.

### QI-43 · CliffordRadon

[Clifford Radon Stabilizers](https://github.com/0thernes/clifford-radon-stabilizers/tree/cbb2846917db0f586e6204b9fa2381eba870c7c9), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected unchanged from release zenodo-2026-11-28. The four modules build on Atlas Lean v4.37.0-rc2. The upstream third-party notices are retained for attribution, with their separate CC-BY-4.0 licence. No referenced third-party software is in the selected closure. Prime local dimension p, positive qudit count ℓ, natural level L, and a rational phase function on (ℤ/pℤ)^ℓ in the level-L recursive finite-difference class. Level zero means constant modulo one; at level L+1 every directional difference has level L. The phase is a sum modulo one of ℓ single-qudit functions of the coordinates and r = (p^ℓ − 1)/(p − 1) − ℓ single-qudit functions of linear forms with zero affine shift. Every summand remains in the level-L class. The selected declaration uses the defined finite-field phase-function model. The stabilization, normalized-state construction and uniqueness claims of the broader result are outside the selection. Human scientific review pending.

### CM-31 · LeanAsteroidPairs

[LeanAsteroidPairs](https://github.com/alexodas/LeanAsteroidPairs/tree/051e283bf7132aab4f7254cd6f13d1a9b2c8126d), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected from v0.1.0. The model assumes a differentiable trajectory with mutual Newtonian and external relative acceleration, positive clearance, an external-force anchor bound and spatial Lipschitz bound on a specified initial ball, and the strict displacement and angular-momentum inequalities in the certificate. These hypotheses give separation greater than the target radius at every target time in the observation window. Human scientific review pending.

### NE-23 · ArrowEncodedRing

[arrow-of-time-lean](https://github.com/sajadcosmos/arrow-of-time-lean/tree/1196c29d8527caccb118095a081bda2109c1839f), Apache-2.0, upstream v4.28.0. Selected source prefix with a Lean compatibility edit. See the vendored PORTING.md.

Selected from v1.0 with the original file prefix and a one-line Mathlib compatibility edit. The forward and reversed finite encoded records are built from the stipulated Bernoulli direction law, with a finite nonempty label space, a label permutation, and a Boolean label function. The selected results give a relative-entropy rate, a total-variation and Bayes-error relation, and likelihood-ratio fluctuation identities. Their scope is the finite record laws. The identification with a physical dynamical entropy production requires the specified external model. Human scientific review pending.

### EL-33 · MaxwellThreeEqualCharges

[yooeonwoo/maxwell-three-equal-charges-lean](https://github.com/yooeonwoo/maxwell-three-equal-charges-lean/tree/7071d9b92fa329003551f1dbd4ad5365b55b8619), release `v1.0.0`, commit `7071d9b92fa329003551f1dbd4ad5365b55b8619`, Apache-2.0.

The upstream Solution.lean is placed under MaxwellThreeEqualCharges/Solution.lean with identical bytes to avoid a module-name collision with Crystallographic. In MaxwellThreeEqualCharges/EqualSignsH1.lean, expose Finsupp.single_apply in pack_coeff and use public polynomial coefficient-list and degree lemmas in pack_coeffList to accommodate Mathlib and module visibility changes. These two proof changes are credited to GPT-6.1 Sol medium. The selected theorem and both helper statements are unchanged.

Three pairwise distinct points in Euclidean three-space, real nonzero charges of equal absolute value, and nondegenerate Hessian of the inverse-distance potential at every off-source critical point. The theorem treats exactly three point charges of equal nonzero magnitude. Unequal magnitudes, larger charge configurations and degenerate equilibria are outside the bound. Human scientific review pending.

### EL-34 · MyopiaTolerance

[hamiltoneyeinc/p06-myopia-tolerance-benchmark](https://github.com/hamiltoneyeinc/p06-myopia-tolerance-benchmark/tree/155af8774a61c3288d541afc5b16d504cde7b47f), release `v1.0.0`, commit `155af8774a61c3288d541afc5b16d504cde7b47f`, Apache-2.0.

Selected Lean source copied unchanged.

The concentric treatment fraction is 1 − (r_c/R)^2 for R ≥ r_c > 0. With treatment fraction f_t, dose is f_t(add power − lag) and asymptotic coherent Strehl is (1 − f_t)^2. The area-weighted dose and asymptotic coherent Strehl are prescribed scalar models. A full wave-optics derivation, a geometrical prediction of pupil overlap under decentration and clinical efficacy are outside this selection. Human scientific review pending.

### QI-44 · FourQubitErasure

[jagritvats/quantum-channel-majorization](https://github.com/jagritvats/quantum-channel-majorization/tree/63cc7994bd3b69c6b6f47cb70f8c046d52fc2a43), release `v1.1.0`, commit `63cc7994bd3b69c6b6f47cb70f8c046d52fc2a43`, MIT.

Selected Lean source copied unchanged.

For any 16 × 16 matrix over Gaussian integers, the theorem family relates defined one-, two- and three-qubit erasure sums, trace multiples of the identity and the four-qubit spin flip. The selected results are exact Gaussian-integer matrix identities. Spectral majorization of the four-qubit depolarizing channel and results for arbitrary complex density matrices are outside the selected Lean statements. Human scientific review pending.

### EL-35 · PresbyopiaOptics

[hamiltoneyeinc/p10-presbyopia-pharmaco-stack](https://github.com/hamiltoneyeinc/p10-presbyopia-pharmaco-stack/tree/acaf9c39b01b7822e30981f9bdb133ebb7d6abd0), Apache-2.0, release `v1.0.0`.

Two exponential chain-rule proofs use the current composition normal form and the positive-denominator inequality uses div_lt_div_iff₀. These proof compatibility changes are credited to GPT-6.1 Sol medium. The module imports the single Atlas copy of OptoFormalWave2.MyopiaTolerance from EL-34 (release v1.0.0, commit 155af8774a61c3288d541afc5b16d504cde7b47f). The separate commercial-data terms and upstream NOTICE are retained.

For distinct real rates the specified Bateman aqueous-compartment function satisfies its driven ODE. The optical statements compare center-near and center-distance models with complementary pupil fractions and the stipulated asymptotic coherent Strehl formula. The statements concern prescribed pharmacokinetic and optical models. A drug-to-pupil coupling theorem, equal-rate Bateman solution, full wave optics and clinical outcomes are outside this selection. Human scientific review pending.

### FL-27 · FractionalWaveML

[Yanbo-Wang-SH/ML-zeros-lean](https://github.com/Yanbo-Wang-SH/ML-zeros-lean/tree/30c1ac95d13a8b47d12b39a94161e71bc35ce71a), Apache-2.0, release `v1.0.0`.

The 50-module dependency closure rooted at PaperVerify.MLWaveExample was copied unchanged.

The modal spectral model uses a positive Dirichlet eigenvalue and a two-component real datum. Its specified Mittag–Leffler propagator has an explicit two-component formula. Vanishing of one nonzero datum is equivalent to vanishing of the full mode and to a zero of the selected scalar function. The exceptional-order and time classification assumes the explicit finite-cap zero, exhaustiveness, ordering, junction and positivity hypotheses, with the defined tail functions above index 400. Full spatial PDE existence and unconditional finite-cap certification are outside this selection. Human scientific review pending.

### AM-32 · UniversalPhysicsTensor

[Universal-Physics-Tensor](https://github.com/danielsimonjr/Universal-Physics-Tensor/tree/4d59d5bab14faa64378d514fc240124b4ec11241), MIT, upstream v4.34.1. Unchanged files, no porting edits.

Selected unchanged from release v18.3.0. Relocated the byte-identical module to UniversalPhysicsTensor.BrillouinShift to keep the upstream lowercase lean directory separate from the Lean toolchain namespace on case-insensitive filesystems. Selected Lean source is MIT; the separately licensed atlas data are outside the selection. Isotropic equal-wavevector scattering with scalar phase matching, the optical wavenumber law and linear acoustic dispersion supplied. The frequency shift is 2nv sin(θ/2)/λ for 0 ≤ θ ≤ π, with value 2nv/λ at backscatter. The scalar phase-matching law and linear acoustic dispersion are supplied. The declaration covers the frequency shift in this model. Anisotropy and scattering amplitudes are outside its scope. Human scientific review pending.

### NE-24 · ExactPhysicsThermo

[exact-mathematics-and-physics](https://github.com/david-vostrak/exact-mathematics-and-physics/tree/abfb42683943efeef84d4f093e4709782bd792d7), Apache-2.0, upstream v4.34.1. Unchanged files, no porting edits.

Selected unchanged from release v4.0.0. The standalone module was relocated from 07-additional-lean4-modules/physics-and-monographs/vol1_g5_unified_thermo_bridge.lean. A finite rational partial trajectory protocol with positive forward and reverse normalizations, thermal base 0 < u/v < 1, integer work labels, positive forward row weights, and a supplied rowwise exponential-weight relation. A cap bounds a power of the canonical dispersion certificate by a power of the thermal base. Coarse cells and their integer work parameters are supplied separately. The cap implies D·k ≤ b times the weighted excess work. Pairing the canonical doubled heights maximizes the pairing denominator. For the supplied coarse cells the contaminated total envelope is bounded by the matched envelope. The coarse cells are independent inputs. No reconstruction of the coarse cells from the protocol is asserted. The theorem is a finite rational certificate; continuum fluctuation laws and the derivation of microscopic reversibility are outside its scope. Human scientific review pending.

### QI-45 · QuantumLeanLeap

[QuantumLeanLeap](https://github.com/FangHean/QuantumLeanLeap/tree/0d8679df92f07a1e6236059660707c7cf161de0d), Apache-2.0, upstream v4.33.1. Unchanged files, no porting edits.

Selected unchanged from release v0.1.0. Any natural register count m and one marked label among four. Each register starts in the uniform state. The parallel phase action uses the same singleton marker at each register, followed by the tensor power of the defined four-dimensional diffusion. The output is exactly the basis vector with the marked label in every register. The construction uses a shared target, one application of the parallel phase action and explicit state amplitudes. Query lower bounds and general search-space sizes are outside this selection. Human scientific review pending.

### EL-36 · TorusLatticePhysics

[torus-physics](https://github.com/fiedorowiczsz-eng/torus-physics/tree/8722eac552b24489784fdd8018d066232da1a41b), Apache-2.0, upstream v4.37.0-rc1. Unchanged files, no porting edits.

Selected unchanged from release v2.2.0-audited. On the cubic grid (ZMod N)³, use the same backward-difference divergence in the residual and continuity step. Electric and current edge fields, node charge, and time step Δt are real. Update E to E − Δt J and ρ to ρ − Δt div J. At each node the updated div E − ρ equals its initial value. The selected theorem covers the current contribution and the matched discrete charge step. The coupled Maxwell update with magnetic curl, numerical convergence, and the repository’s other model claims are outside the selection. Human scientific review pending.

### SM-22 · DimerMonomer

[sntntHb/dimer-monomer-bosonization-lean4](https://github.com/sntntHb/dimer-monomer-bosonization-lean4/tree/bf749186ff9ef87f101a42897eca61f224ea2ee3), MIT, release `v1.0.0`, upstream Lean `v4.36.0`.

Selected Lean source copied unchanged.

In the defined finite exterior-action model, dimer insertions preserve the difference of the two generator counts. An initially imbalanced monomer insertion makes the balanced top-form coefficient vanish after any successful sequence of dimer insertions. The determinant identity assumes common row and column sign factors and yields covariance up to their product. A topological equivalence of geometric string paths, statistical sums over coverings and continuum bosonization are outside the selected statements. Human scientific review pending.

### CP-24 · SphericalHelmholtz

[sntntHb/spherical-helmholtz-lean4](https://github.com/sntntHb/spherical-helmholtz-lean4/tree/3a097e9d33263ac8f92b837b4f138196640ceee1), MIT, release `v1.0.0`, upstream Lean `v4.36.0`.

Selected Lean source copied unchanged.

The spherical norm constraint gives a cleared-denominator radius formula on finite configurations. For a specified excess free-energy density, the discrete slab force at fixed total magnetization differs from that at fixed magnetization density by an explicit density shift, with a quadratic specialization. The model uses the upstream abstract ring and ordered-field interfaces. The excess free-energy density is an input. The Berlin–Kac partition integral, the infinite-lattice free energy and the phase transition remain outside this selection. Human scientific review pending.

### EL-37 · MagneticHolonomy

[lluiseriksson/magnetic-holonomy-gauge-qms-ricci-collapse](https://github.com/lluiseriksson/magnetic-holonomy-gauge-qms-ricci-collapse/tree/e15c4687fb1bc9a4d6d966932925141afec74206), MIT, release `v1.0.1`, upstream Lean `v4.36.0`.

Selected Lean source copied unchanged.

The defined edge difference conjugates the target by diag(u,1) and subtracts the source. The selected statements give the unit-phase identity result, the action on off-diagonal observables and the lower-right entries of associated quadratic and cross terms. The statements concern one encoded edge over Gaussian integers. A graph generator, quantum Markov semigroup, spectral discontinuity and Ricci curvature are outside the selected claims. Human scientific review pending.

### FL-28 · NSKeyEstimate

[ns-tether-key-estimate-refutation](https://github.com/BenFrohman/ns-tether-key-estimate-refutation/tree/ee1ba8fd9745f52a3e2464b72c47f5e97c3ba8a1), Apache-2.0, upstream v4.22.0. Selected proof-only Mathlib compatibility port. See the vendored PORTING.md.

Selected from v1.0.2 with a proof-only Mathlib compatibility port. The explicit periodic trigonometric velocity is divergence free and its vorticity norm is bounded by 6|A|, attained at the origin. At that point the vorticity-equation expression has third component 6A(A−ν). The amplitude can be chosen so this expression exceeds C−k(6A)² for ν>0 and k>0. The selection concerns the specified initial field and scalar comparison. It assumes no construction of an evolving Navier–Stokes solution. Human scientific review pending.

### CM-32 · LagrangeThreeBody

[lagrange-three-body-lean](https://github.com/hkjtsgmc79-boop/lagrange-three-body-lean/tree/b265d5560ef71e555b9666ff8d9becfb9c7cfd0f), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected unchanged from v0.5.1. Positive gravitational constant, three positive masses and positive prescribed side length yield a nonstationary equilateral planar Newtonian orbit for all real time. The positions and velocities are periodic with some positive period T, the center of mass remains zero, and T²GΣmᵢ=4π²ℓ³. The theorem gives a positive period rather than a least-period claim. Stability and uniqueness are outside the result. Human scientific review pending.

### GR-29 · GRConservationCounterexample

[general-relativity-lean-proofs](https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/bf37cad2ca363a78f1d5190e7aee0a707c65580c), Apache-2.0, upstream v4.37.0-rc1. Unchanged files, no porting edits.

Selected unchanged from v1.0.0. On the coordinate region t>0, the explicit Lorentzian metric diag(−1,t⁴,t⁴,t⁴) and the zero stress-energy tensor satisfy the two covariant divergence conditions. For every real coupling and cosmological constant they fail the field equation as stated in the module. The selected declaration is a counterexample to the implication, with the contracted Bianchi and field-equation topics represented separately in the directory. Human scientific review pending.

### CM-33 · DampedPendulumExactSeries

[damped-nonlinear-pendulum-exact-series](https://github.com/carlosm-silva/damped-nonlinear-pendulum-exact-series/tree/a496674cbde0ddf8895f4439e2ba1b774a637878), MIT, upstream v4.37.0-rc1. Unchanged files, no porting edits.

Selected unchanged from v1.0.0. In physical time the damped pendulum model has nonnegative damping, positive gravity, and arbitrary initial time, angle, and velocity. The angle of its unique trajectory has unique exact-series coefficients in each of the specified forward and bilateral charts. The convergence and tail estimates apply on each chart's stated time domain. This is a time-domain series result, separate from the undamped period formula. Human scientific review pending.

### QI-46 · TwoQubitMaximalMagic

[two-qubit-maximal-magic](https://github.com/LingyeNBird/two-qubit-maximal-magic/tree/5dabc7205ebef55cfeb7edf1633d455e6000edef), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v1.2. For unit vectors in complex dimension four and every real Rényi order α≥2, the tensor-Pauli stabilizer Rényi entropy is bounded by log((1+3·4^(1−α))/4)/(1−α). A supplied mutually unbiased basis fiducial attains the bound. Maximizing states are exactly its two-qubit Clifford orbit up to a unit global phase, giving 480 distinct pure-state density matrices. For the same entropy bound, every maximizer has concurrence strictly between zero and one. All five results assume α ≥ 2. The fiducial (1, 1, 1, i)/2 is the same vector as the two-qubit witness of QI-48.2 (MultiQubitMUB alltopTwo scaled by 1/2). Human scientific review pending.

### SelfDualPottsStrip

[sntntHb/orb-phys-78-potts-strip-zeros](https://github.com/sntntHb/orb-phys-78-potts-strip-zeros/tree/1b039f81b0d1193537bdceb07529c1f20fdf99c4), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/SelfDualPottsStrip/PORTING.md).

The integer Temperley–Lieb link-state transfer operator is the square of the reflection half-step, up to equality of link-state coefficients. At v = −2 its (2 Ly + 1)-st power is the identity on these coefficients. The selection is limited to finite-strip operator identities. Locations of partition-function zeros and their accumulation sets are outside its scope. Human scientific review pending.

### AgoraPhysics

[xaviercallens/SocrateAI-Scientific-Agora-Physique-Cinetique](https://github.com/xaviercallens/SocrateAI-Scientific-Agora-Physique-Cinetique/tree/7f853aba1c4fde51a0125317bd11d6704eff2265), MIT, release `v1.2.0`, upstream Lean `v4.31.0`. See [the port record](../vendor/AgoraPhysics/PORTING.md).

The zero-sound file preserves upstream credit for the g3 definition and three supporting lemmas from the same author's QuantumFluids ZeroSound.lean at c91d1b3. These helpers support the bracket and have no separate catalogue entries.

For F > 0 and an assumed real s > 1 solving (s/2) log((s+1)/(s−1)) − 1 = 1/F, the root obeys 2 exp(−2−2/F) ≤ s−1 ≤ F. Existence, asymptotic sharpness and experimental validation are outside the selected result.

For nonzero real frequency a, the normalized cosine integral over the flat velocity interval [−1, 1] equals sin(a)/a. This sinc profile tends to zero as a tends to +∞. The scope is a single free phase-mixing mode. Human scientific review pending.

### DaviesHeisenberg

[lluiseriksson/davies-heisenberg-cut-witness-v2](https://github.com/lluiseriksson/davies-heisenberg-cut-witness-v2/tree/a1a3296e71cb4175f0bf8c25f44bb6f851a37ba5), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/DaviesHeisenberg/PORTING.md).

The finite-matrix model uses transpose and diagonal weights over an abstract scalar field. A symmetric zero-frequency jump commuting with the weights gives a weighted commutator square. A Bohr pair with a nonzero lowering ratio satisfying diag(s)L = r L diag(s) gives a sum of two weighted commutator squares. Nonnegative weights and rate and a positive ratio yield a nonnegative pair form in the ordered scalar model. A complex quantum semigroup construction and nonlinear entropy laws are outside this selection. Human scientific review pending.

### Potts4CrossingLog

[sntntHb/potts4-crossing-log-lean4](https://github.com/sntntHb/potts4-crossing-log-lean4/tree/9d503758e9655480fd78383087212c9636835615), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/Potts4CrossingLog/PORTING.md).

An explicit eleven-by-eleven matrix encoded in Z[√2] squares to 32 times the identity before normalization. A separate polynomial identity relates the orbifold, U(1) and SU(2) profile expressions on three free integer arguments. The integer profile arguments supply no real logarithms or conformal cross ratios. Lattice crossing probabilities, the scaling limit and finite-size asymptotics are outside this selection. Human scientific review pending.

### EulerPalaisSmale

[sntntHb/euler-2d-palais-smale-failure-lean4](https://github.com/sntntHb/euler-2d-palais-smale-failure-lean4/tree/4dba5489d63b85f6748a7396987ec18a4f7267f2), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/EulerPalaisSmale/PORTING.md).

Explicit rational formulas encode shear energy, squared norms and squared distances for two families. For integer s ≥ 1 the first family satisfies boundedness and uniform separation in the encoded norms. Its vanishing variation estimates use the hypotheses supplied by the Variation record. The second family has no increasing positive-index Cauchy subsequence for its encoded distance. A continuous Sobolev space, torus integration, identification with the Euler action derivative and the continuous Palais–Smale problem are outside this selection. Human scientific review pending.

### NonAbelianGluing

[sntntHb/nonabelian-gluing-variety-lean4](https://github.com/sntntHb/nonabelian-gluing-variety-lean4/tree/4dbf48694b188be79902a0d41e67901fbba7081a), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/NonAbelianGluing/PORTING.md).

Given the formal groups, actions and compatible restriction maps, matched boundary data yield a bijection between realizable twists modulo left and right stabilizer actions and the defined glued-state space. A finite S3 example covers the group by two specified double cosets. Constructing smooth Yang–Mills jet spaces or establishing global compact-Lie or gauge-fixing results is outside this selection. Human scientific review pending.

### QuantumFluids

[xaviercallens/SocrateAI-Scientific-QuantumFluids](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumFluids/tree/2d02997ac219c857eaed5d0e2c8dd6b90e4b98c7), MIT OR Apache-2.0, release `v1.23.0`, upstream Lean `v4.34.1`. See [the port record](../vendor/QuantumFluids/PORTING.md).

On a finite phase sequence with equal endpoint phases, principal differences in (−π, π] sum to an integer multiple of 2π. The sampled circulation defined by scaling this sum by ħ/m is an integer multiple of 2πħ/m, with one quantum attained by an explicit four-step loop. The statements quantify over real ħ and m as defined in Lean, with physical nonzero mass understood when interpreting the quotient. Identification with continuum circulation, adequate sampling and branch ambiguity at π require separate analysis. Human scientific review pending.

### IsingPottsLadder

[lluiseriksson/ising-potts-ladder-os-gap-v4](https://github.com/lluiseriksson/ising-potts-ladder-os-gap-v4/tree/dac897509aa17dc72dbbd751f26abca47d0d8c66), MIT, release `v1.0.0`, upstream Lean `v4.36.0`. See [the port record](../vendor/IsingPottsLadder/PORTING.md).

For a q-state path with integer equal-spin and unequal-spin weights, the microscopic open path sum is a transfer-power pairing. Constant and zero-sum modes obey their two respective scalar action formulas, and the selected power theorem gives q-scaled entries and trace. A four-state identity gives the open path sum for any integer transfer array, including the specified scaled two-leg ladder. The explicit unnormalized basis transforms that ladder array into a scaled 2+1+1 block form. Analytic mass gaps, real exponential Boltzmann weights, continuum limits and GNS completion are outside the selected result. Human scientific review pending.

### QI-47 · GaussianEOFCert

[gaussian-eof](https://github.com/gerardo-adesso/gaussian-eof/tree/1d70fb1a181a9ff1e194363f7a535d68aec9245e), Apache-2.0, upstream v4.35.0-rc4. Unchanged files, no porting edits.

Finite index type, m pairs with parameters κ, α, β, w satisfying Hyp (all positive, κ² ≤ αβ, κ cosh w − w = (α + β)/2), nonnegative Schmidt coefficients c, four weighted matrix-element sum rules and a nonnegative explicit second variation. The conclusion is that both defined squeezed annihilation test-vector matrices vanish. The matrix model, the CCR-derived sum rules and the Euler and second-variation identifications are explicit inputs. The complete Gaussian entanglement-of-formation optimality theorem is outside this selection. Human scientific review pending.

### QA-25 · AncillaCollapseRicci

[ancilla-collapse-entropic-bakry-emery](https://github.com/lluiseriksson/ancilla-collapse-entropic-bakry-emery/tree/d98d9d63d38b9e0e21b62222756e8530afd07362), MIT, upstream v4.36.0. Unchanged files, no porting edits.

H and mu are symmetric integer 2x2 matrices; psi arbitrary integer 2x2. twoL=2HMH-H^2M-MH^2. Defines commutator dpsi, cross term and fourGamma2 and proves the trace-expression identity. No positivity/density hypothesis or general operator mean/complete curvature theorem is certified by this selection. QA-13 GKSL generator classification is different; no proof dependency inferred. Human scientific review pending.

### PP-27 · D4TrialityCert

[d4-triality-ym-symanzik-dichotomy](https://github.com/lluiseriksson/d4-triality-ym-symanzik-dichotomy/tree/0c100b2855bec3e9e2986d2d04fcdf307a5b03a4), MIT, upstream v4.36.0. Unchanged files, no porting edits.

The upstream release describes Lean 4.36.0 in its source header and documentation. Computes d4PosRoots.length=12 and Boolean equality m0RawEntry(ri,rj)=36 delta_ij-6 ri.dot(rj) at every listed root pair. The physical 2/3 rescaling, acoustic/optical eigenspace classification and continuum Yang-Mills/Symanzik or OS-positivity conclusions are interpretation or separate manuscript claims, not this theorem. PP-01 gauge covariance and lattice flux/Bianchi entries are distinct. Human scientific review pending.

### CP-27 · UndecidablePhaseDiagram

[Apsiape/undecidable-phase-diagram](https://github.com/Apsiape/undecidable-phase-diagram/tree/007fbc270ce5769847d70e25733f608e3a82822a), release `v1.2.0`, upstream Lean `v4.35.0`. The Lean sources are available under [MIT](../vendor/UndecidablePhaseDiagram/LICENSE-MIT.txt) or [Apache-2.0](../vendor/UndecidablePhaseDiagram/LICENSE-APACHE-2.0.txt). See [the eight compatibility edits](../vendor/UndecidablePhaseDiagram/PORTING.md) and [the v1.2.0 paper](https://doi.org/10.5281/zenodo.24144192).

H1 assumes the at-most-one conclusion of Dobrushin’s criterion for a quasilocal specification with Dobrushin constant below one. H2 assumes the ferromagnetic zero-field square-lattice Ising plus state with local convergence, translation invariance and the DLR identity. Under H1 and H2, the stated finite-alphabet interaction on ℤ² is translation invariant and nearest-neighbour and uses energies 0, 1 and +∞. For each machine and n ≥ 1, the disjoint positive rational-endpoint windows give exactly one translation-invariant Gibbs measure for nonhalting inputs and at least two for halting inputs. At every positive inverse temperature there are uncountably many non-translation-invariant Gibbs measures. For a fixed universal machine, membership of the uniqueness set is undecidable given a pair of natural numbers presenting a positive rational inverse temperature. The universal-machine existence theorem uses neither H1 nor H2. Scope is the hard-constraint model, the specified windows and the rational uniqueness problem. Human scientific review pending.

### QI-48 · MultiQubitMUB

[multi-qubit-mub-nonexistence](https://github.com/LingyeNBird/multi-qubit-mub-nonexistence/tree/737cbc5d6730161586b974215ea5aea95960fe54), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v1.1. The predicate requires a complex unit vector and a partition of its n-qubit Pauli orbit into 2^n labels, with orthogonality within each class and squared overlap 2^(−n) between distinct classes. The two results give nonexistence for n≥3 and existence at n=2. Human scientific review pending.

### MB-21 · CertifiedDFTRDMCertificate

[certified-many-body](https://github.com/ppatrick007/certified-many-body/tree/ac1248f5ce10e69ccb84993e37fbf92f1fedd03e), MIT, upstream v4.37.0-rc1. Unchanged files, no porting edits.

Selected unchanged from v1.0.0. The result concerns an affine semidefinite relaxation of a trace energy, with explicitly supplied real PSD D, Q and G constraints, a supplied trace value c and a dual certificate given by one LDL factorization, two Gram multipliers and a trace-adjoint identity. The trace remains an explicit hypothesis. The selection makes no identification with MB-09’s ordered-pair convention. Human scientific review pending.

### CD-30 · HeavyFermionKondoFlow

[heavy-fermions](https://github.com/lege-artis/heavy-fermions/tree/215a9381b8cf78978b99fede4e7621f0ea5cf787), Apache-2.0, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v0.5.0. The assumed perturbative beta functions in the dimensionless coupling are g′=g² and g′=g²−g³/2. The one-loop solution formula and the exact scale invariants are verified on the supplied real solution interval, for positive coupling at one loop and 0<g<2 at two loops. Human scientific review pending.

### FL-30 · CutCellSymmetry

[Fastaxx/cutcell-symmetry-lean](https://github.com/Fastaxx/cutcell-symmetry-lean/tree/b51b19c15ae81e3736f52258106498b65de992f2), Apache-2.0, release `v1.0.1`, upstream Lean `v4.34.0`.

Selected the six original `LeanVerif/` modules plus the umbrella module. All selected Lean source files are byte-preserved.

Finite two-phase cut-cell diffusion with supplied positive volumes, face weights and interface measures, incidence cancellation and uncut moment identities. Both phase conductivities and the interface partition factor are positive. The Green identity yields an equivalent weak steady scheme. Positive definiteness and unique steady solvability assume both phases satisfy the gradient-kernel connectedness condition, a nonempty interface and at least one anchored phase. With both phases unanchored the null modes are the specified constants. The interface Schur form represents harmonic-extension energy and the Dirichlet-to-Neumann pairing. The homogeneous time update has nonincreasing energy for θ ≥ 1/2, nonnegative phase densities, positive step size and a pair of admissible states satisfying the weak step. Geometric realization of the input moments and convergence to a continuum PDE are outside the formalized scope. Human scientific review pending.

### QD-19 · ParticleOccupation

[ChrisBergstromBeamish/particle-reconstruction-lean-proofs](https://github.com/ChrisBergstromBeamish/particle-reconstruction-lean-proofs/tree/0de92126cea0d37ea33569319ce513d65c437747), Apache-2.0, release `v1.2.0`, upstream Lean `v4.37.0-rc1`.

Selected `collapse/collapse-from-observation/CollapseFromObservation/Basic.lean` and `Joint.lean` from the pinned repository. All selected Lean source files are byte-preserved. Software metadata appears in the [exact DataCite release record](https://doi.org/10.5281/zenodo.24695588).

For finite complex amplitudes the occupation matrix contracts over the environmental index. It expands into branch outer products weighted by environmental overlaps. Orthonormal tags eliminate cross terms and yield invariance under independent branch rephasing. If the system branches are pairwise orthogonal and at least two have positive squared norm, the reduced matrix cannot be a single outer product. The selected declarations concern finite, potentially unnormalized amplitudes. The cited DOI identifies the pinned software release. The source claims about particle internal spaces, an outcome-selection law and a dynamical collapse mechanism are outside the selected declarations. Human scientific review pending.

### QI-49 · FrobPgrsQecc

[frob-pgrs-qecc-lean4](https://github.com/ramuza0113-sketch/frob-pgrs-qecc-lean4/tree/538790515bf660f6f5b39b55270f706eb34757a0), release `v1.0.0`, upstream Lean `v4.35.0`. See the [Apache-2.0 licence](../vendor/FrobPgrsQecc/LICENSE) and [port record](../vendor/FrobPgrsQecc/PORTING.md).

For finite fields of cardinalities q and q² with an algebra structure, NSC matrices satisfy AA† = J and A†JA = I for 2 ≤ s ≤ q. Any n₀ ≥ 2 distinct canonical projective points admit one-sided nonzero scaling for a Frobenius-twisted Hermitian-orthogonal pair when the sum of the two polynomial parameters is at most the length and the specified full-line exceptional pair is excluded. Four explicit Hermitian self-orthogonal families give a middle-block scaling under their family hypotheses. The vendored code constructs finite-field symplectic subspaces with dimension and dual-weight bounds. The Hilbert-space stabilizer correspondence and quantum recovery maps are outside this selection. Human scientific review pending.

### QA-26 · QuantumSubRiemannianCollapse

[lluiseriksson/quantum-subriemannian-ricci-collapse](https://github.com/lluiseriksson/quantum-subriemannian-ricci-collapse/tree/740198e4066e5d0c1a311bfb1c1610b9436ed197), release `v1.0.2`, MIT, upstream Lean `v4.36.0`. Vendored the upstream Lean module unchanged from [`lean/QuantumSubRiemannianCollapse.lean`](https://github.com/lluiseriksson/quantum-subriemannian-ricci-collapse/blob/740198e4066e5d0c1a311bfb1c1610b9436ed197/lean/QuantumSubRiemannianCollapse.lean#L465-L482). The Lake target enables autoImplicit to preserve upstream elaboration of its numeral instances.

For two fixed symmetric integer 4×4 generators and X=A+tB built from fixed symmetric integer matrices A and B, the selected declarations give Γ₁(X,X)₀₀=2 and 2Γ₂(X)₀₀=22+2t for every integer t, and rule out any integer lower bound Γ₂(X)₀₀≥KΓ₁(X,X)₀₀ uniformly in t. QA-25 gives a distinct 2×2 single-generator trace identity. Scope is the pointwise integer matrix witness. Entropic Ricci curvature, minimal dimension and all-dimension claims are outside this selection. Human scientific review pending.

### QA-27 · LocalFriendlinessPolytope

[dispunge/CovariantRecordHorizonsAAE](https://github.com/dispunge/CovariantRecordHorizonsAAE/tree/8e964152044699807a59df984b34caebeaf16dec), release `v1.1.1`, MIT, upstream Lean `v4.36.0`. Vendored the upstream Lean module unchanged from [`lean/CovariantRecordHorizons/LFPolytope.lean`](https://github.com/dispunge/CovariantRecordHorizonsAAE/blob/8e964152044699807a59df984b34caebeaf16dec/lean/CovariantRecordHorizons/LFPolytope.lean#L114-L129).

The explicit integer Corr15 lists encode the deterministic local-hidden-variable vertices and the Local Friendliness vertices, including the stipulated PR sub-boxes. Four functionals satisfy their specified bounds on the Local Friendliness list. At Genuine LF bound 6, the local-hidden-variable list has 14 tight vertices and the homogeneous rank computation gives 12 for its tight set and 15 for the Local Friendliness tight set. The selected declarations certify list inequalities and ranks computed by the explicitly defined reduction. Derivation of the vertex lists from a measurement model and identification of the reduction with an abstract affine-rank theorem are outside this selection. Human scientific review pending.

### MD-17 · StrangNonAcceleration

[strang-nonacceleration-lean](https://github.com/nawafbourabee/strang-nonacceleration-lean/tree/e0f78bf6cea7337e575521483671c534492b5443), release `v1.2.0`, upstream Lean `v4.34.0-rc2`. The archived software [licence](../vendor/StrangNonAcceleration/LICENSE) is Apache-2.0. The selected Lean sources match the release bytes.

A position–velocity sequence over a real module follows the defined O-B-A-B-O update for arbitrary map g, real h, r and σ, and arbitrary noise sequences. The position recurrence has momentum r², step coefficient h²(1+r²)/2 and a specified linear combination of consecutive noise inputs. The first step takes h ≠ 0 and a supplied auxiliary position related explicitly to the initial velocity. The scalar identities assume σ² = 1 − r². The selection covers pathwise algebra from Proposition 2.1. Gaussianity, independence, expectations, mixing and non-acceleration of the Markov chain are beyond this selection. Human scientific review pending.

### QI-50 · TaperedMajoranaWeight

[tapered-majorana-kraft-lean4](https://github.com/p1us-chh/tapered-majorana-kraft-lean4/tree/70a4e976351e475cd9e70fa5caf8d76a3cb0c7b4), release `v1.0.0`, upstream Lean `v4.36.0`. The archived software [licence](../vendor/TaperedMajoranaWeight/LICENSE) is MIT. The selected Lean sources match the release bytes.

Phase-free Pauli words use Boolean X/Z vectors and binary symplectic anticommutation. For 2n pairwise anticommuting words on n modes with xor-product Z at a prescribed pivot, the minimum total support off the pivot is R(n) = 2nh + 3(n − 3^h), h = floor(log₃ n). Every feasible frame contributes 2n pivot letters, and for n ≥ 2 exchanging one word for the pivot Z gives a strictly lighter unrestricted frame. For two positive spin blocks of u and d modes and distinct prescribed pivots, the attained minimum off both pivots is R(u)+R(d). This selection addresses phase-free support costs. Operator equivalence, simulation complexity and the separate labelled-Kraft and triangle-factor targets lie outside its scope. Human scientific review pending.

### GR-30 · QuantyraNullCone

[quantyra-null-cone-lean](https://github.com/Quantyra/quantyra-null-cone-lean/tree/51846e81eecbc24d004ef0ec6c621c8ad90e8e52), release `v0.1.0`, upstream Lean `v4.30.0`. The archived software [licence](../vendor/QuantyraNullCone/LICENSE) is Apache-2.0. See the [one import compatibility fix](../vendor/QuantyraNullCone/PORTING.md) and the upstream [notice](../vendor/QuantyraNullCone/NOTICE). The upstream manuscript has a separate CC-BY-4.0 licence.

n > 0, m ≥ 16, r > 0, mr = 1, injectivity of both real coordinates, a point in every open grid cell, and a pair of strict total orders whose intersection is the strict product order. The v-coordinate empirical CDF differs from t by at most 2r on [0,1], and the number outside the interior is at most 20rn. A single global exchange of the two orders aligns both ranks to within 30rn of the respective coordinate ranks for all points in [4r, 1−4r]². The original specialized form assumes unit-square coordinates off grid lines, both marginal discrepancy bounds and the normalized boundary bound. The result is deterministic finite rank control in a 1+1-dimensional null-coordinate model. Continuum stability and sampling theorems are outside the selected Lean scope. Human scientific review pending.

### QI-51 · QPCPPilot

[qpcp-proofs](https://github.com/qpcpconjecture/qpcp-proofs/tree/de41768dcdab3e91e18be6c9757e10aadd122c04), release `v0.1-pilot`, upstream Lean `v4.36.0`. The archived software [licence](../vendor/QPCPPilot/LICENSE) is MIT. The selected Lean files match the pinned release.

Complex matrices are indexed by n-qubit bit strings. The selected pilot declarations cover commutation on disjoint supports, Hermiticity of sums of Hermitian local terms, attainment of the infimum of the real part of the expectation, existence of a unit ground-energy eigenvector for Hermitian matrices, and the classical minimum for a diagonal cost operator. QI-51.2 and QI-51.4 overlap with the finite-dimensional Hermitian observables of QM-01, and QI-51.3 to QI-51.5 overlap with QM-02, which gives the Rayleigh–Ritz bound and attainment starting from the least eigenvalue. This selection starts from the variational infimum in an explicit qubit coordinate model. The pilot definitions are draft upstream. Quantum PCP hardness and gap amplification are outside this selection. Human scientific review pending.

### QI-52 · ElasticBB84

[elastic-opaque-qkd](https://github.com/steve8323/elastic-opaque-qkd/tree/bc23206b4c22849a8e9630fe0a10cd3dd4967779), release `v4.0.1`, upstream Lean `v4.36.0`. The archived software [licence](../vendor/ElasticBB84/LICENSE) is MIT. The selected Lean files match the pinned release.

The four real BB84 states use exact rational square-root-of-two arithmetic. Bob measures in Alice’s preparation basis. Eve measures and resends in either the same or conjugate basis, giving bit error probabilities 0 and 1/2 respectively. Her uniform basis choice gives a sifted-bit error probability of 1/4 for each preparation. Only this single-bit attack model is selected. Human scientific review pending.

### QI-53 · QuarticQueryModel

[quartic-query-lean](https://github.com/wcook04/quartic-query-lean/tree/f192def14f95a3aff7da5866f35be7b565595e1d), release `v1.0.2`, upstream Lean `v4.36.0-rc2`. The archived software [licence](../vendor/QuarticQueryModel/LICENSE) is Apache-2.0. The selected Lean files match the pinned release.

Finite complex states have a query index, Boolean answer bit and finite workspace. The Boolean oracle permutes basis labels, preserves the norm and is an involution. A computational-basis projection splits the squared norm between complementary branches. Finite adaptive programs with unitary, query, projection and Boolean output nodes have total output mass equal to the initial squared norm. This selection covers the finite quantum model and its normalization. The nearly quartic query-complexity separation is outside its scope. Human scientific review pending.

### QA-28 · NonTracialAncillaCollapse

[non-tracial-kms-ancilla-collapse-ricci](https://github.com/lluiseriksson/non-tracial-kms-ancilla-collapse-ricci/tree/f06fcd28fc89d5e0884c28ce008df4cd755e2195), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from v1.0.0. Arbitrary integer p and q and a 2×2 block matrix with 2×2 integer blocks. The upstream formulas fix the generator and scaled carré-du-champ operators. The difference between the scaled iterated carré-du-champ and its specified multiple has zero off-diagonal blocks and the same remainder 8pq(D−A)ᵀ(D−A) in both diagonal blocks. The equality does not establish an operator-order bound, a complex KMS semigroup or arbitrary ancilla dimension.

Original declaration anchors at fixed release v1.0.0

- [NonTracialAncillaCollapse.BlockMat2.gad_exact_complete_curvature_identity](https://github.com/lluiseriksson/non-tracial-kms-ancilla-collapse-ricci/blob/f06fcd28fc89d5e0884c28ce008df4cd755e2195/lean/NonTracialAncillaCollapse.lean#L457)

### QI-54 · SchurClifford

[schur-clifford-frontier](https://github.com/0thernes/schur-clifford-frontier/tree/85ad40a9d20816d917f999f17ecab2fcd3b3ab7b), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected unchanged from zenodo-2026-11-28. Finite vectors over the upstream commutative-ring interface, subspaces CX contained in D, degree d at least one, and a coefficient vector in the d-th Schur defect. The local power phase on D is unchanged under translation by any vector of CX. This is an algebraic invariance statement without a unitary implementation theorem. Same ring and finite subspaces, a cubic Schur-defect vector, and a witness r in D where six times the cubic phase is nonzero. The cubic phase is CX-translation-invariant on D and is not of degree at most two on D. Degree at most two is the upstream predicate IsDegLe2: a decomposition into a constant, an additive part and a quadratic part whose polarization is additive in its first argument. The sufficient witness is stronger than nonzero phase alone over general rings. The declaration does not assert the converse or a logical-unitary classification.

Original declaration anchors at fixed release zenodo-2026-11-28

- [SchurClifford.Pillar2.t2a_schur_defect_auto_css_promotion](https://github.com/0thernes/schur-clifford-frontier/blob/85ad40a9d20816d917f999f17ecab2fcd3b3ab7b/lean/SchurClifford/Pillar2Defect.lean#L133)
- [SchurClifford.Pillar2.t2b_cubic_defect_logical_nonclifford](https://github.com/0thernes/schur-clifford-frontier/blob/85ad40a9d20816d917f999f17ecab2fcd3b3ab7b/lean/SchurClifford/Pillar2Defect.lean#L276)

### QI-55 · Qrig

[qrig](https://github.com/ShashiQubit/qrig/tree/954210f7830c8d2911e29ac731b02cd23c5356fe), Apache-2.0, upstream v4.28.0. Unchanged files, no porting edits.

Selected unchanged from v1.1.0. Two circuits of the same arity, a Boolean control value, a vector input and local base-gate actions. Controlling the sequential composition has the same vector action as sequentially applying the individually controlled circuits. Only the upstream vector semantics and locality hypothesis are checked. This is a soundness result for the equation. One circuit, a vector input and local base-gate actions. Successive negative and positive control of the same circuit have the vector action of the identity wire in parallel with that circuit. The equality is in the upstream denotation, covering arbitrary local actions. Two circuits of equal arity, a vector input and local base-gate actions. Positive control of the second circuit commutes with negative control of the first in vector semantics. No assertion of general commutation for controls that act on the same control branch.

Original declaration anchors at fixed release v1.1.0

- [Qrig.ctrl_seq](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L122)
- [Qrig.complementarity](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L204)
- [Qrig.ctrl_comm](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L228)

### QI-56 · WeylQutritStabilizer

[0thernes/weyl-magic-stabilizer-frontier](https://github.com/0thernes/weyl-magic-stabilizer-frontier/tree/0cc704bf8af7cbaa0d5005ba72d200dc58d90033), Apache-2.0, release `zenodo-2026-11-28`, upstream Lean `v4.35.0`.

Selected Lean modules are byte-preserved. Retained source licences and notices: `LICENSE`, `LICENSE-DOCS`, `THIRD_PARTY_NOTICES.md`, `CITATION.cff`.

For integers a²+b²=c², the encoded cyclotomic qutrit vector (0,c,−(a+bi)) has equal squared overlaps with its eight nonidentity Weyl–Heisenberg displacements. Physical normalization of such vectors requires c ≠ 0. The (3,4,5) vector has exactly three stabilizing elements within the finite projective Clifford enumeration, and two independent basis vectors share the indicated eigenvalue of each of these elements. The lattice-free result concerns the encoded stabilizer action. It supplies a candidate witness relevant to Erew and Goldstein’s Conjecture 1 (arXiv:2512.19657v2). The general identification of the encoding with the full complex Clifford group and the separate Singer-code claims remain outside these indexed statements. Human scientific review pending.

### QI-57 · NativeFockThermal

[Englund-Garage/axiomatic-world-model](https://github.com/Englund-Garage/axiomatic-world-model/tree/2ca03b3c88ebaace917268e3790171b2a2bc371a), MIT AND Apache-2.0, release `v0.2.1`, upstream Lean `v4.36.0`.

Selected Lean modules are byte-preserved. Retained source licences and notices: `LICENSE`, `NOTICE`, `LICENSES/Apache-2.0.txt`.

On the bosonic occupation-number Fock space ℓ²(ℕⁿ), a nonnegative per-mode mean N defines a normalized positive state with product geometric diagonal. The selected results certify the thermal matrix-element condition, finite energy in the specified domain, uniqueness among states satisfying that matrix-element condition and entropy n·g(N) with g(N)=(N+1)log(N+1)−N log N. The product thermal weight has mean total photon number nN. For any positive trace-one operator on a Hilbert space with an orthonormal basis indexed by ℕⁿ and finite mean total photon number e, the entropy is at most n log(r+1) + e log((r+1)/r) for every r > 0 and, for n ≥ 1, at most n·g(e/n), the variational maximum-entropy property of the thermal state. The imported slice has no AxQMLib dependency. Entropy-power and channel-capacity claims are outside this scope. Human scientific review pending.

### EM-12 · FermionicKernelSign

[tripp-smith/gecp-kernel-structure](https://github.com/tripp-smith/gecp-kernel-structure/tree/6b78379bea00b9f16dba2b9a2c532d5f728542c3), Apache-2.0, release `v1.2.0`, upstream Lean `v4.33.0`.

GECPKernelStructure/Matrix/CauchyBinet.lean adapts the tie-break subproof to the current Tuple.IsStable formulation on weak inequalities. Injectivity of the strictly monotone tuple makes the tied indices equal. No declaration hypotheses or conclusions changed.
GECPKernelStructure/Fermionic/ExponentialTotalPositivity.lean uses the current Nat.strong_induction_on case name and explicitly simplifies Finsupp.single in the polynomial coefficient calculation. Retained source licences and notices: `LICENSE`, `PROVIDER_NOTICES.md`, `CITATION.cff`.

For the dimensionless kernel K(t,ω)=exp(−tω)/(1+exp(−ω)), strictly increasing real time and frequency tuples give strict sign (−1)^(n choose 2) for every n×n sampled matrix determinant. Independently, the absolute spectral-weighted integral error is bounded by ε times the L¹ norm of the real integrable weight if the kernel error is bounded by ε almost everywhere. The latter assertion takes the error bound as a premise. Numerical approximation rates, pivot-specific computational certificates and analytic continuation lie outside the selection. Human scientific review pending.

### QI-58 · AsymptoticQubitMagic

[LingyeNBird/asymptotic-multiqubit-magic](https://github.com/LingyeNBird/asymptotic-multiqubit-magic/tree/a5ff7acfe7cb9628fb045b8a33023295c35031d4), MIT, release `v1.0`, upstream Lean `v4.36.0`.

Selected Lean modules are byte-preserved. Retained source licences and notices: `LICENSE`, `CITATION.cff`.

For arbitrary unit pure n-qubit states with n=2 or n≥4 and d=2ⁿ, the fourth tensor-Pauli moment is at least 2d/(d+1)+16(d−1)/(d⁴(d+1)³), strictly above the Welch expression. It follows that the squared nonidentity tensor-Pauli expectations cannot all equal 1/(d+1). The bound concerns this tensor-Pauli action. It does not classify all SICs or optimize the asymptotic magic rate. The upstream CFF DOI placeholder supplies no bibliographic identifier. Human scientific review pending.

### QF-37 · YangMillsLatticeStrongCoupling

[javadnoorb/yang-mills-lean](https://github.com/javadnoorb/yang-mills-lean/tree/9bc1ca18f0670d6d80c020e516c65c34e156b1af), Apache-2.0, release `v6-controls`, upstream Lean `v4.32.0`.

StrongSpec.lean uses RingHom.id ℂ for the Mathlib semilinear MultilinearMap API, restoring the original ℂ-linear map type. Fixer GPT-6.2 Sol medium.
StrongCoupling.lean and Clustering.lean use the current Finset.prod_le_prod₀ name for monotonicity of products with nonnegative factors. Source hypotheses and conclusions are unchanged.
Clustering.lean places its proof-internal namespace under YangMills.Strong.ClusteringProof to avoid duplicate declarations (including Attached and plaqGraph) when imported alongside AreaLaw.lean. LatticeGap.lean opens that namespace for its proof; the public strongCouplingClustering declaration name and type are preserved.
YMStrongGap.lean qualifies the five moved geometry helpers to retain the same plaquette reduction and public theorem type after namespacing. Retained source licences and notices: `LICENSE`, `NOTICE`, `CITATION.cff`.

Use the Wilson measure on periodic four-dimensional lattice tori at fixed lattice spacing. The area law at small nonnegative inverse coupling β assumes a normalized left-invariant Haar link measure and a nontrivially acting scalar centre, with both doubled rectangle side lengths fitting the torus. Clustering applies to bounded measurable finite-link observables with separated supports and an arbitrary probability single-link law. In particular, Haar plaquette-trace correlations have exponential distance decay. Claims concern fixed-spacing strong coupling and do not establish a transferred spectral gap or continuum existence. Human scientific review pending.

### NE-26 · MetriplecticBracket

[metriplectic-world-model](https://github.com/BenFrohman/metriplectic-world-model/tree/49e4d8e89451366b8a04b74154a2fbe977557aa5), Apache-2.0, upstream v4.30.0-rc1. Unchanged files, no porting edits.

An abstract generator with antisymmetric P, symmetric nonnegative G, P(·,dS)=0 and G(·,dH)=0. It conserves energy and produces nonnegative entropy. The along-trajectory results assume the derivatives equal the generator; no trajectory existence, bilinearity, Jacobi identity or particular physical evolution is established. Human scientific review pending.

### QI-59 · TzapLean

Total trace under qubit reset and computational-basis measurement with classical memory. Selected from [`v0.9.0`](https://github.com/qqq-wisc/tzap/tree/1a0552cb78ed9fb991f96760eef64e37583a7be8). The input is a family of finite complex matrices over bit-string basis states, indexed by the classical memory. Reset sums two Kraus conjugations. Measurement overwrites a valid classical bit and discards the outcome when the classical index is out of range. Both steps preserve the sum of block traces for arbitrary input matrices. This selection formalizes the explicit circuit memory update. It does not establish full compiler correctness, positivity, or complete positivity of a general instrument. Human scientific review pending. [Porting record](../vendor/TzapLean/PORTING.md).

### EL-38 · SzlVerifiedFrontier

Thickness perturbation bound for a single lossless propagation factor. Selected from [`v0.1.0`](https://github.com/szl-holdings/szl-verified-frontier/tree/371acbfc3bcbc2153da935d9977386783fd297f6). For a fixed real wavenumber k≥0 and arbitrary real d and δ, the complex propagation factor P(d)=exp(idk) obeys |P(d+δ)−P(d)|≤k|δ|. The derivative and unit-modulus identities are supporting steps. This result bounds the scalar factor in an ideal lossless layer. It gives no bound for multilayer reflection, transmission, absorption, or an experimental device. Human scientific review pending. [Porting record](../vendor/SzlVerifiedFrontier/PORTING.md).

### QF-38 · PositiveGeometryEmergentSpaceTime

Finite Legendre expansions of explicit Lovelace–Shapiro residue polynomials. Selected from [`uopg-2026.11.04`](https://github.com/savanc/UOPG-Emergent-Spacetime/tree/4413eef2db7b080e3e2330944e66a99703c416df). Four supplied real polynomials, labelled ρ, f₂, ρ₃ and f₄ in the upstream amplitude convention, are expanded in the first four Legendre polynomials with exact coefficients. The even sum and odd difference of the f₂ polynomial select degrees two and one respectively. The indexed identities certify algebra for these inputs. A derivation from a meromorphic scattering amplitude, physical coupling extraction, and particle-spectrum claims lie outside the selected declarations. Human scientific review pending. [Porting record](../vendor/PositiveGeometryEmergentSpaceTime/PORTING.md).

### SM-24 · TokenThermoSchottky

[token-thermodynamics](https://github.com/pragyaangaur/token-thermodynamics/tree/433930f55f0e54fe89bc5c6f141c0fd6c3a5aea7), MIT, upstream v4.36.0. Unchanged files, no porting edits.

The finite canonical model has one ground level of energy 0 and g excited states of energy Δ>0, with kB=1. The unique positive-temperature heat-capacity maximum is a Schottky peak. It is not a thermodynamic phase transition. Human scientific review pending.

### SM-02.5, SM-25.1 · RegisterGravity

[AlphaLatitude/RegisterGravity](https://github.com/AlphaLatitude/RegisterGravity/tree/40f29151aff4157965ca1fbe83acb2bf915303cd), Apache-2.0, release `v18-79`, upstream Lean `v4.35.0-rc2`. The entropy module is copied unchanged.

On a finite nonempty state space, the Gibbs distribution maximizes Shannon entropy at its mean energy over nonnegative normalized distributions with that same mean. The inverse temperature is any real number. The entropy of a product of independent Bernoulli laws is the sum of the binary entropies. The product identity also holds algebraically for arbitrary real parameters. The selected module proves finite entropy identities. Human scientific review is pending. [Porting record](../vendor/RegisterGravity/PORTING.md).

### CD-31 · RFFieldMoments

[rf-heisenberg-lean](https://github.com/yeahplus/rf-heisenberg-lean/tree/22b235eb69a65223b6bb5b6a887bea3107152666), Apache-2.0, upstream v4.24.0. Unchanged files, no porting edits.

Each coordinate is uniform on [-t,t] for t>0 and sites are independent under the product law. The second and fourth moments, fourth cumulant and a block sub-Gaussian bound are selected. This does not establish a ground-state or phase-transition theorem for the Heisenberg Hamiltonian. Human scientific review pending.

### QI-60 · QuantumQueryComplexity

Release [`v0.2.0`](https://github.com/troyjlee/quantum-query-complexity/tree/5a2a60f2d2855a1a5bd178ff56b7c4589179b97b), upstream Lean `v4.35.0-rc2`. See the [Apache-2.0 licence](../vendor/QuantumQueryComplexity/LICENSE) and [port record](../vendor/QuantumQueryComplexity/PORTING.md).

Finite quantum registers and inputs with a unitary value oracle, reversible preparation, basis readout and a marking routine that negates the good component and fixes the bad component of the prepared state. On each input the original success probability is at least p₀ > 0. The iteration range m is positive and m√p₀ ≥ 1. Four trials with uniformly randomized iteration counts and first-success selection return a valid candidate with probability at least 2/3 on every input. The same finite quantum setup and marking condition, positive iteration range m, and a candidate y that is invalid on the chosen input. The probability of returning some y is zero. Finite preparation and marking routines of query lengths S and C. Choose 0 < p₀ ≤ 1 and the iteration range m = ⌈1/√p₀⌉. The fixed budget for the amplified algorithm is at most 16(S+C)/√p₀ queries. The inequality counts oracle calls to the query model. It does not bound gate count or runtime. Human scientific review pending.

Original declaration anchors at the pinned release

- [QuantumQueryComplexity.AmpSetup.solvesWithErrorOn_amplified](https://github.com/troyjlee/quantum-query-complexity/blob/5a2a60f2d2855a1a5bd178ff56b7c4589179b97b/QuantumQueryComplexity/Quantum/Amplitude/Amplification.lean#L225)
- [QuantumQueryComplexity.AmpSetup.amplified_prob_some_of_not_good](https://github.com/troyjlee/quantum-query-complexity/blob/5a2a60f2d2855a1a5bd178ff56b7c4589179b97b/QuantumQueryComplexity/Quantum/Amplitude/Amplification.lean#L142)
- [QuantumQueryComplexity.AmpSetup.amplifiedBudget_le_real](https://github.com/troyjlee/quantum-query-complexity/blob/5a2a60f2d2855a1a5bd178ff56b7c4589179b97b/QuantumQueryComplexity/Quantum/Amplitude/Amplification.lean#L263)

### QI-61 · MonoidProduct

Release [`v0.5.0`](https://github.com/troyjlee/monoid-product/tree/c93c9497a680a8d37fa620b144c827e8b6108537), upstream Lean `v4.35.0-rc2`. See the [Apache-2.0 licence](../vendor/MonoidProduct/LICENSE) and [port record](../vendor/MonoidProduct/PORTING.md).

Finite nonempty input index type of size n and counter coordinate type of size r, and positive cap k. Each queried element is an r-tuple in {0,…,k}, with products formed by componentwise capped addition. The general negative-weight adversary bound for the canonical product function lies between √(n min(n,kr))/4 and 16√(n min(n,kr)). The selected theorem concerns the adversary quantity. The bounded-error query-complexity characterization and broader semigroup results are outside the selected declaration. Human scientific review pending.

Original declaration anchors at the pinned release

- [MonoidProduct.advPM_cappedProd_sandwich](https://github.com/troyjlee/monoid-product/blob/c93c9497a680a8d37fa620b144c827e8b6108537/MonoidProduct/Capped/Theta.lean#L301)

### QI-62 · TrineDiscriminationBound

[obscure-conjectures](https://github.com/study8677/obscure-conjectures/tree/82d5c527d0175dc42acdf87b186da31673071e95), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from release v1.3.0. The custom ordered-field and star-algebra interfaces support three explicit effects that sum to one and are nonnegative under positive linear functionals. A sum-of-squares certificate bounds the weighted functional expression by (√3/2 − 2/3) times total mass, with a normalized specialization. Concrete complex matrix instances and the Helstrom optimization bridge remain outside this selection. Human scientific review pending.

### GR-31 · ModemSchwarzschild

[The Exceptional Universe](https://github.com/modemuser/physics/tree/1bd79e3cd0acb384e4d51b016f0d5d5d17dfec57), Apache-2.0, upstream v4.35.0. Selected theorem extraction.

Selected from release v0.1. Extracted N_sq_schwarzschild with its upstream namespace and unchanged declaration and proof body. Replaced the original imports Mathlib and Physics.E8.Basic with the real-number module and the FieldSimp, Positivity and Ring tactic modules. The rest of the upstream file and its project dependencies are outside the selected closure. Extraction and import changes by GPT-6.2 Sol medium. Real nonnegative mass M and positive isotropic radius ρ. The formula uses R = ρ(1 + M/(2ρ))². The square of (1 − M/(2ρ))/(1 + M/(2ρ)) equals 1 − 2M/R. The declaration relates the supplied lapse expressions. The tensor coordinate transformation and the vacuum Einstein equations are outside its scope. Human scientific review pending.

### QD-20 · UniverseQubit

[universe](https://github.com/gianlucamazza/universe/tree/97b4efbe3782f19ecffe2cfca61e1930bd3ea3d5), MIT, upstream v4.34.1. Unchanged files, no porting edits.

Selected unchanged from release v1.0.0. The two-dimensional formal rotation U = cI − is(n·σ) obeys the adjoint-product identity and preserves the quadratic norm modulo the relations c² + s² = 1 and nₓ² + nᵧ² + n_z² = 1. Its amplitudes are formal polynomials over Gaussian integers. The results concern the encoded rotation and quadratic form. Human scientific review pending.

### CM-34 · FinitumCausality

[proofs](https://github.com/Scientia-finita/proofs/tree/249badd2b28f0a87ee225832bd589f6e644ce4a7), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected unchanged from release v1.0.0. At integer time t the output of a radius-one local deterministic update at x depends only on the initial sites x−t through x+t. In Boolean Rule 30, flipping one bit flips the right-front bit exactly t sites away at tick t on every background. The scope is the discrete local update model. Human scientific review pending.

### QI-63 · CodeTablesPropagation

[codetables.de-](https://github.com/Mehardeep-Singh-GG/codetables.de-/tree/c0113915d92e2525356c44fdca0393d778295fcb), MIT, upstream v4.16.0. Unchanged files, no porting edits.

Selected unchanged from upstream commit c0113915. In the encoded trace-symplectic model, pure puncturing of an n-site code with distance at least d ≥ 2 gives a pure (n−1)-site code with one more logical degree and distance at least d−1. Binary Type II shortening gives conditional nonexistence implications from parameters [23,1,9] to [24,0,10], with separate lower-bound and exact-distance predicates. The selected modules do not provide the premise or validate a record-code certificate. Human scientific review pending.

### AC-18 · PlumbPhotonFlux

[plumb](https://github.com/plumblang/plumb/tree/85cec04424108a5e1c891d398969447522a525a4), BSD-3-Clause, upstream unknown (no Lean toolchain for this example). Unchanged files, no porting edits.

Selected from release v0.4.0. A photon bundle has reciprocal area distance (1+z)d_A and energy and arrival rate each reduced by 1+z. The selected theorem proves the corresponding luminosity-to-flux and fourth-power dimming laws. A surviving flux fraction s² increases the inferred distance by 1/s. The geometric FLRW derivation in AC-17 has separate hypotheses. Human scientific review pending.

### QI-64 · MubDimensionBound, ThreeQubitMubEntropy

[solved-conjectures](https://github.com/idirectships/solved-conjectures/tree/f5dcb32648a390efe22004360e81c51a357929a0), MIT, upstream unknown (no toolchain for this standalone file). Declaration subset port. [Porting record](../vendor/MubDimensionBound/PORTING.md).

Selected from release v2026.12.10-teorth93a-wowii. Any m mutually unbiased orthonormal bases of ℂ^d with d ≥ 2 (orthonormal within each basis, squared overlap 1/d between vectors of distinct bases) satisfy m ≤ d+1. The proof uses the nonnegativity of the squared norm of a second-moment defect, which is proved, not assumed. The source selection comprises the dimension bound and its declaration dependencies. Human scientific review pending.

[ThreeQubitMubEntropy](https://github.com/huangliangmengdie/three-qubit-mub-entropy/tree/300226b72f1dd751a6dd82a73c43782b76aadf95), MIT, upstream Lean v4.36.0. For a finite field equipped with the characteristic-two character and phase refinements in `Spread.System`, QI-64.2 gives the Kronecker-delta inner product of the prescribed kets in each row and QI-64.3 gives squared overlap 1/|K| between kets in distinct rows. The d=8 attainment certificate and the Shannon entropy bounds remain outside the selected declarations. Human scientific review pending. [Porting record](../vendor/ThreeQubitMubEntropy/PORTING.md).

### GR-32 · CyclicFueterStress

[Cyclic-Fueter-Theory-Lean](https://github.com/Kurokawa-rijio/Cyclic-Fueter-Theory-Lean/tree/f6b68f4abca57e99e2cfc477486b9552be173dc3), MIT, upstream v4.15.0. Declaration subset port. [Porting record](../vendor/CyclicFueterStress/PORTING.md).

Selected from release v0.6.0. In the defined spherical magnetic SU(2) ansatz, the stress components obey −ρ+p_r+2p_T=0. The cap profile gives an isotropic pressure equal to one third of the energy density. The neck profile gives a radial pressure −ρ and tangential pressure ρ. The theorems use the specified profiles and nonzero denominators. Human scientific review pending.

### QI-65 · QleisliQft

[Qleisli](https://github.com/MGYamada/Qleisli/tree/c194dfdaf36dbdab44288ec7dcc4bb57a3679150), Apache-2.0, upstream v4.35.0. Unchanged files, no porting edits.

Selected from release v0.3.2. The normalized complex Fourier matrix on ℤ/Nℤ is an isometry for nonzero N. Both inverse laws hold for the operational coefficient matrix of a quantum Fourier graph when the upstream graph checker and graph denotation return successfully for the supplied width and entry. The temporary projected interface is the one in this release. Human scientific review pending.

### QI-66 · PPTThreeQubit

Release [`v0.2`](https://github.com/cmbant/ppt-gme-three-qubit/tree/28f3b5458d2e8f3928709908a8159c26ea15e1f8), upstream Lean `v4.34.0`.
See the [code licence](../vendor/PPTThreeQubit/LICENSE) and the [selected-module port record](../vendor/PPTThreeQubit/PORTING.md).
The [paper on Hexagon](https://hexagonmath.org/2611.00329v1) gives the family and witness in Theorem 1.

Complex 8×8 matrices in the three-qubit computational basis. The family is ρ(t)=B X(t) B†, where B is the fixed five-column matrix Bs(1) and X(t)=diag(t,3t,3,3,1)/(7(t+3)). For real t>29/9, the matrix cannot be expressed as a finite sum of rank-one operators generated by vectors each product across one of the three single-qubit cuts. At t=10/3 the witness trace is −3/133 and the same non-biseparability conclusion holds. The selection proves exclusion of the biseparable decomposition. Positivity, trace-one normalization, the partial-transpose positivity interval and rank bounds belong to separate results. Human scientific review pending.

Original declaration anchors at the pinned release

- [PPTThreeQubit.ppt3_family_gme](https://github.com/cmbant/ppt-gme-three-qubit/blob/28f3b5458d2e8f3928709908a8159c26ea15e1f8/lean/PPTThreeQubit/FamilyGME.lean#L65)
- [PPTThreeQubit.ppt3_family_explicit_member](https://github.com/cmbant/ppt-gme-three-qubit/blob/28f3b5458d2e8f3928709908a8159c26ea15e1f8/lean/PPTThreeQubit/FamilyGME.lean#L89)

### EL-39 · LeanBioPassiveRC

Release [`v0.1.0`](https://github.com/fractastical/leanbio/tree/5735f7de0d5c2889f7ab41642cd344c30dd99993), upstream Lean `v4.35.0`, Apache-2.0.

The network has identical capacitances and leak conductances, a common leak equilibrium, and nonnegative gap-junction conductances. For a supplied global solution and a nonempty network with symmetric conductances, the mean voltage displacement from equilibrium obeys the exact exponential relaxation law. With arbitrary nonnegative conductances, componentwise initial bounds that also enclose equilibrium persist forward in time. Human scientific review pending.

[Selected modules, upstream paths and licence](../vendor/LeanBioPassiveRC/PORTING.md).

### CP-28 · SelfCorrectingQuantumMemory

[Xiangwen Wang’s Self-Correcting-Quantum-Memory](https://github.com/wang-xiangwen/Self-Correcting-Quantum-Memory/tree/c936dbe9e4480339d3e79e51a4b5600ce718849a), MIT Lean source, release `v1.0.0`, upstream Lean `v4.36.0`. Atlas selects `PaperA.FKMarginal` and its three local dependencies. The only change is a two-line matrix-rank API port by GPT-6.1 Sol medium. [Porting record](../vendor/SelfCorrectingQuantumMemory/PORTING.md).

Finite labelled vertices and edges with specified endpoints. Sample the q=2 Fortuin–Kasteleyn occupied edge set, then a uniform binary cycle supported on that set. For a real edge penalty w_e, set p_e=2 exp(−w_e)/(1+exp(−w_e)). The edge-configuration marginal vanishes off the incidence kernel over F₂. On that kernel it is a configuration-independent prefactor times the product of exp(−w_e) over selected edges. The algebraic identity allows real penalties. Nonnegative penalties give admissible bond probabilities. CP-15 concerns the Potts partition sum. This selection gives a finite classical marginal and does not establish any quantum-memory threshold or lifetime. Human scientific review pending.


### SM-26 · Five-column cancellation in a complex-weight Ising spin transfer

[richardcharlesclarke/single-row-ising-permanent](https://github.com/richardcharlesclarke/single-row-ising-permanent/tree/c4e761f4b49502c961951c028369bf045aadceae), CC0-1.0, release `v4.0.2`, upstream Lean `v4.36.0`. See [the port record](../vendor/SingleRowIsingPermanent/PORTING.md).

For complex arrival field h ≠ 0, −1, one can choose a complex bond parameter a such that the initial field and the five bond steps a, a, 0, −a, −a act by a nonzero scalar on arbitrary two-spin amplitudes. Equal-spin bond weight is 1 and unequal-spin bond weight is the chosen complex parameter. This selection covers exact finite transfer algebra. Positive real Boltzmann weights, permanent encoding and thermodynamic limits lie outside the result. Human scientific review pending.


### SM-27 · Saturation of a capped binary entropy maximum

[Apsiape/save-work-by-waiting](https://github.com/Apsiape/save-work-by-waiting/tree/7399191020f4974e2b06fca3206bd15c97e31812), MIT, release `v1.0.2`, upstream Lean `v4.30.0`. See [the port record](../vendor/BinaryResetEntropy/PORTING.md).

For real c and a cap p between 1/(1 + exp c) and 1, the maximum of the binary entropy h(y) minus c times y over [0,p] is log(1 + exp(−c)). The optimizer is the two-level Gibbs probability. This selection covers the constrained scalar problem. Operational waiting advantage and channel coding are outside the result. Human scientific review pending.


### NE-27 · Energy preservation and injectivity of a finite-shell reset assignment

[Apsiape/work-price-of-letting-go](https://github.com/Apsiape/work-price-of-letting-go/tree/2e28da68a85cbeb699cd058b4623c04fea492799), MIT, release `v1.1.0`, upstream Lean `v4.30.0`. See [the port record](../vendor/FiniteShellReset/PORTING.md).

The initialized states have memory x, stock shell j, microstate z and an excited battery. The given assignment resets memory to zero and preserves shell plus battery excitation energy for j ≤ J. For positive K it is injective on valid initialized states. This selection concerns the explicit finite-shell assignment. A full unitary extension and an operational work bound lie outside the result. Human scientific review pending.


### NE-13 · Finite classical Reeb–Wolf identity and exact-erasure obstruction

[mischa-thisness/PhysProof](https://github.com/mischa-thisness/PhysProof/tree/a79b445f052357aafcf5fd98001ae24ca32c2236), CC0-1.0, release `v0.4.0`, upstream Lean `v4.36.0-rc2`. See [the port record](../vendor/PhysProof/PORTING.md).

The exact classical identity splits βQ into the finite system's entropy decrease, final mutual information, and the relative entropy of the final bath state to its initial Gibbs state. The initially uncorrelated system and nonempty finite Gibbs bath evolve by a joint bijection. For a full-support bit in this model, the final error stays positive and exact erasure is impossible. Both statements allow arbitrary real β. The existing classical heat bound is already covered by NE-13.4. Human scientific review pending.

### QF-39 · Pointwise zero-external-momentum kernel cancellation for a two-species Cartesian scalar model

[chenjunzhou/single-light-cone](https://github.com/chenjunzhou/single-light-cone/tree/8d9f8c6f8ff9750d575c5d6709e5aa5535f6bf26), MIT for the selected Lean code, release `v1.0.0`, upstream Lean `v4.36.0-rc2`. [Source and notice record](../vendor/GoldstoneMatching/PORTING.md).

For the specified two-species Cartesian scalar model, real quartic, portal and condensate parameters enter explicit radial inverse and angular denominator formulas in one sector at zero external momentum. The sector condensate, both angular denominators and the radial determinant must be nonzero. The displayed tadpole plus quartic minus bubble expression then vanishes pointwise. Loop integration, analytic continuation, and general Goldstone or common light-cone claims lie outside the result. Human scientific review pending.

### QD-21 · Positive time-unit rescaling of finite quantum Hamiltonians and their first spectral gap

[teknoquants/THE-PHYSICAL-CLOCK-UNDER-SPATIAL-BLOCKING-IN-SU-N-LATTICE-YANG-MILLS](https://github.com/teknoquants/THE-PHYSICAL-CLOCK-UNDER-SPATIAL-BLOCKING-IN-SU-N-LATTICE-YANG-MILLS/tree/27859b01a6f3f945883d8226ca6ad1e7e0014f80), MIT for the selected Lean code, release `v1.0.0`, upstream Lean `v4.36.0`. [Source and notice record](../vendor/FiniteHamiltonianTimeScaling/PORTING.md).

Let T and V be symmetric endomorphisms of a finite-dimensional complex inner-product space, with gE and gB positive. For x = gE·gB and ξ = gE/gB, H = (x/2)T + V/x and Hξ = (gE²/2)T + V/gB² satisfy Hξ = ξH. Real eigenvalues and the first positive gap above a ground eigenspace, whenever the indicated two levels exist, scale by ξ while the corresponding eigenvectors agree. The result allows ground-level degeneracy. No Wilson operators, blocking dynamics or continuum mass gap are constructed. Human scientific review pending.

### QI-67 · ComplexnessNetworks

[Apsiape/complexness-networks](https://github.com/Apsiape/complexness-networks/tree/c6926bbe2d7b49ecbcd42c69a03b79bfa071a4a7), MIT selected Lean source, release `v1.0.4`, upstream Lean `v4.30.0`. Selected only `lean/InvisibleSector/ComplexnessNetworks.lean` with its root licence. [Porting record](../vendor/ComplexnessNetworks/PORTING.md).

The Bell component arrays Φ⁻ and Ψ⁺ are unnormalized. If the outer product of two real two-component vectors equals a linear combination of these arrays entry by entry, both coefficients vanish. This gives the real product-vector obstruction in the explicit two-rebit plane. The four-rebit frame-bus identities of QI-33 concern a different construction. Density-operator support identification and finite-copy conversion claims lie outside the selected declaration. Human scientific review pending.

### EL-40 · YeeAxialBenchmark

[tomzhu0225/vlasov-maxwell-pic-benchmark](https://github.com/tomzhu0225/vlasov-maxwell-pic-benchmark/tree/df84b392f55dca98356b462950b86ed63e90e27b), MIT selected Lean source, release `v2.0.3`, upstream Lean `v4.34.1`. Selected only `lean/YeeAxial.lean` with its root licence. [Porting record](../vendor/YeeAxialBenchmark/PORTING.md).

Electric and magnetic fields are real functions on the unbounded integer cubic grid. For fixed real r, the step adds r times the forward curl of B to E, then subtracts r times the backward curl of the new E from B. Initially vanishing backward magnetic divergence, axial magnetic component, and axial backward electric curl remain zero at every natural step. The backward curl of an axial potential with E=0 gives compatible initial data. EL-36 treats a different current/charge update. Stability, numerical convergence, finite boundaries, and particle dynamics lie outside the selection. Human scientific review pending.


### QI-68 · Mean binary Pauli syndrome disagreement under uniform sampling

[Ailun-Zhang/universal-entanglement-distillation](https://github.com/Ailun-Zhang/universal-entanglement-distillation/tree/f57098eb1ce92ed0e56a142149439cf7cb122721), MIT, upstream Lean `v4.36.0`. See [the port record](../vendor/UniversalDistillation/PORTING.md).

Uniform sampling of all binary Pauli labels, including the identity, gives mean symplectic syndrome disagreement 1/2 against any fixed nonzero label and zero against the zero label. The theorem is a finite counting result on Pauli labels. Human scientific review pending.


### QF-40 · Centered trace positivity and transfer annulus for finite Dirac–Clifford histories

[aravindkarthigeyan/vacuum-relative-stability](https://github.com/aravindkarthigeyan/vacuum-relative-stability/tree/5cc384467baa0157fcd2a494135cbdad32768e8f), Apache-2.0, upstream Lean `v4.35.0`. See [the port record](../vendor/QEDTransferAnnulus/PORTING.md).

For finite Dirac–Clifford transfer matrices built from admissible piecewise-constant free and kick steps with a positive mass floor and positive total free time, the centered trace is positive real. Roots of the characteristic polynomial split across an annulus and pair by inverse complex conjugation, with multiplicity. Human scientific review pending.


### SM-28 · First simple poles in rational Ising overlap coefficients under sector-sum hypotheses

[Amoiner/ising-overlap-poles](https://github.com/Amoiner/ising-overlap-poles/tree/f4227df4964b332df2c206e92f63160f93756357), MIT, upstream Lean `v4.36.0`. See [the port record](../vendor/IsingDfinite/PORTING.md).

The formal Ising overlap sector model gives first simple poles at primitive roots of unity with nonzero residues, and implies non-D-finiteness of its bivariate overlap coefficient. The input includes analytic identifications as hypotheses. SM-35 adds density of the coefficient poles and constructs a synthetic sector-sum instance. Together these cover the explicitly conditional scope of SM-28. Identifying the sector data with the physical Ising pressure and proving an analytic natural boundary remain separate questions. Human scientific review pending.


### CM-35 · Jerk of a collision-free inverse-square trajectory

[YenidoganKursat/two-body-lambert-liouvillian-lean4](https://github.com/YenidoganKursat/two-body-lambert-liouvillian-lean4/tree/221dd8aec2e5ab08d512ea7222daeb37944d0b01), MIT, upstream Lean `v4.33.0`. See [the port record](../vendor/TwoBodyDerivatives/PORTING.md).

The third and fourth derivatives of position have explicit formulas for collision-free inverse-square trajectories in a real inner-product space, assuming the position and velocity equations and constant K = ‖v‖² − 2μ/‖r‖. Human scientific review pending.


### QF-41 · Gauge covariance of SU(N) plaquette holonomy on the integer four-lattice

[zxpeng2007/yang-mills-lean4-phase1](https://github.com/zxpeng2007/yang-mills-lean4-phase1/tree/5378e562b2586bee5760d6abece4cd9a00c5ad0e), MIT, upstream Lean `v4.36.0`. See [the port record](../vendor/YangMillsPlaquetteCovariance/PORTING.md).

On the integer four-lattice with SU(N)-valued link variables, the holonomy around a plaquette transforms by conjugation at its base site under an arbitrary local gauge transformation. Human scientific review pending.


### QD-22 · Failure of stochastic divisibility at π/4 for a Pauli-X qubit

[andresdambrosio/IndivisibleStochasticMechanics](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/tree/aaac204dfa52512ec2e56930b056ec7ca69195e8), Apache-2.0, upstream Lean `v4.37.0-rc1`. See [the port record](../vendor/IndivisibleStochasticMechanics/PORTING.md).

The configuration-probability matrices of the qubit generated by H = σₓ, with ℏ = 1, are indivisible. At π/4 no column-stochastic post-factor family reproduces later matrices. The explicit sine-cosine matrix is the Hamiltonian propagator. Human scientific review pending.

### QA-29 · MatrixSplitDSP

Release [`v1.0.0`](https://github.com/syz51/matrix-split-dsp-canonical-heun/tree/deb0de881fda52356e964c90324b71c03f002a0c), upstream Lean `v4.36.0`.
See the [MIT grant for Lean code](../vendor/MatrixSplitDSP/LICENSE) and [selected-module port record](../vendor/MatrixSplitDSP/PORTING.md).
The selected results correspond to the two parts of Theorem 5 in the [pinned manuscript](https://github.com/syz51/matrix-split-dsp-canonical-heun/blob/deb0de881fda52356e964c90324b71c03f002a0c/paper/matrix-split-dsp-canonical-heun.pdf).

Finitely many complex channels with a real wavenumber k>0 on [x₀,∞), and an evaluation point x≥x₀. The componentwise derivatives of the vector solution w and w′ satisfy −w″+(Vatt+Vrep)w=k²w. Both matrix potentials have componentwise derivatives and tend to zero. The Hermitian attractive potential satisfies Vatt≤0 and Vatt′≥0 in matrix order. The differences w(s)−exp(iks)v and w′(s)−ik exp(iks)v tend componentwise to zero for a fixed vector v. The repulsive part is Vrep=φB for a fixed Hermitian 0≤B≤I and a differentiable real φ with φ′≤0, φ<k² and φ→0. The envelope factor for the squared norm is 2/(1−φ(x)/k²). The matrix split satisfies −Vrep′≥0 and k²I−Vrep is positive definite, with no commutativity hypothesis. The determinant factor for the squared norm is 2k^(2N)/Re det(k²I−Vrep(x)), where N is the number of channels. The bounds apply to supplied solutions and asymptotics. Existence of Jost solutions, transmission probabilities and scattering matrix properties are outside the selected theorem. Human scientific review pending.

Original declaration anchors at the pinned release

- [MatrixSplitDSP.matrix_schrodinger_jost_envelope_bound_c2](https://github.com/syz51/matrix-split-dsp-canonical-heun/blob/deb0de881fda52356e964c90324b71c03f002a0c/lean/MatrixSplitDSP/Closure/MatrixSchrodingerClosure.lean#L539)
- [MatrixSplitDSP.matrix_schrodinger_jost_det_bound_c2](https://github.com/syz51/matrix-split-dsp-canonical-heun/blob/deb0de881fda52356e964c90324b71c03f002a0c/lean/MatrixSplitDSP/Closure/MatrixSchrodingerClosure.lean#L581)

### PL-23 · Discrete helicity pairs a gauge gradient with a divergence-free field to zero on the periodic 3×3×3 lattice

[aghora-abraham-global-llc/applied-hodge-vol-i-solenoidal-mhd-helicity-lean_formalization](https://github.com/aghora-abraham-global-llc/applied-hodge-vol-i-solenoidal-mhd-helicity-lean_formalization/tree/a3cfbe962b36059c0c0627c97e4db516fca3485ac7ff096f23a9b9c5a13a7577), release `v1.6.0`, upstream Lean `v4.36.0`. [CC-BY-4.0 licence](../vendor/AppliedHodgeVol1/LICENSE) and [extraction record](../vendor/AppliedHodgeVol1/PORTING.md).

The specified cubical periodic lattice has three cells in each direction. For integer-valued cochains, vanishing discrete divergence of B implies that its doubled discrete helicity pairing with the forward discrete gradient of any scalar cochain vanishes. The result covers the gauge term of this pairing on the fixed grid. The continuum minimum-energy and conservation claims of PL-12 remain open. The recorded upstream pin (docs/imports.md, vendor PORTING.md) is a 64-hex tree hash at release v1.6.0, not a 40-hex Git commit SHA; census/libraries.toml records only the upstream Lean version v4.36.0. Human scientific review pending.

### QF-42 · The squared norm of an integer Euclidean two-form bounds the absolute pairing with its Hodge dual

[aghora-abraham-global-llc/qd-special-vol7-lean-verification-final](https://github.com/aghora-abraham-global-llc/qd-special-vol7-lean-verification-final/tree/743d341d430927769e04157d8ad04b9690cf598b6117eb0c535e2d78d8941567), release `v1.6.0`, upstream Lean `v4.36.0`. [CC-BY-4.0 licence](../vendor/QdVol7HodgeStar/LICENSE) and [extraction record](../vendor/QdVol7HodgeStar/PORTING.md).

For arbitrary integer components of a Euclidean four-dimensional two-form, the defined Hodge star exchanges the three complementary oriented pairs. The squared coordinate norm bounds the absolute value of the pairing with the Hodge dual. This is a pointwise algebraic ingredient for the Yang–Mills bound. Connections, curvature, integrated topological charge and continuum Yang–Mills theory are outside its scope. Human scientific review pending.

### MD-18 · An implicit midpoint step reverses when its endpoints and step sign are exchanged

[aghora-abraham-global-llc/tribody-vol2-lean-verification-final](https://github.com/aghora-abraham-global-llc/tribody-vol2-lean-verification-final/tree/ad80ca2b36f2732f04b0a6b971502383516dd8e057a36aeb83b25b29cf42803c), release `v1.5.0`, upstream Lean `v4.36.0`. [CC-BY-4.0 licence](../vendor/TriBodyVol2Midpoint/LICENSE) and [extraction record](../vendor/TriBodyVol2Midpoint/PORTING.md).

For a supplied vector field on pairs of three-vectors over a Lean.Grind.Field, endpoints witnessing the implicit midpoint relation at step h witness the reversed relation at −h. The usual numerical interpretation uses a field of characteristic other than two. Existence, uniqueness, convergence, symplecticity and a particular force law are outside this relation-level result. Human scientific review pending.

### GR-33 · Coordinate identities for the supplied Lense–Thirring acceleration

[aghora-abraham-global-llc/tribody-vol3-lean-verification-final](https://github.com/aghora-abraham-global-llc/tribody-vol3-lean-verification-final/tree/e93eca767a0e195e81ae282aee6de8d745e9d04edafbd8c3ae7d5783213582c6), release `v1.5.0`, upstream Lean `v4.36.0`. [CC-BY-4.0 licence](../vendor/TriBodyVol3LenseThirring/LICENSE) and [extraction record](../vendor/TriBodyVol3LenseThirring/PORTING.md).

For the supplied acceleration a = 2ω × v, the coordinate identities give instantaneous zero work and the torque in the specified axial geometry. A second identity equates two polynomial forms of the acceleration after factoring out the common radial coefficient. The selected statements do not derive the acceleration from Einstein equations or integrate an orbit or its precession. Human scientific review pending.

### QI-78 · Fixed-assignment contextuality bounds for the two-qubit Pauli square and doily

[v2.3.0](https://github.com/0thernes/pauli-doily-bridge/tree/47bd84811a8a3a1e840b512aad6d0f34090c1928), upstream Lean `v4.35.0`. See the [porting and licence record](../vendor/PauliDoilyBridge/PORTING.md).

A fixed Boolean sign assignment to the nine symbolic two-qubit Pauli observables, shared across the six signed square contexts. Every assignment misses at least one context. The all-plus assignment misses exactly one. A fixed Boolean sign assignment to the 15 nonidentity symbolic two-qubit Paulis and the 15 canonical signed commuting triples. Every assignment misses at least three lines. This is the canonical signed symbolic Pauli model with one fixed value per observable. Hilbert-space realization, general contextuality tests, and hardware performance are outside the selection. Human scientific review pending.

- [PauliDoilyBridge.DoilyContextuality.t2b_mermin_square_exact_1](https://github.com/0thernes/pauli-doily-bridge/blob/47bd84811a8a3a1e840b512aad6d0f34090c1928/lean/PauliDoilyBridge/DoilyContextuality.lean#L175)
- [PauliDoilyBridge.DoilyContextuality.t2c_doily_lower_bound_pure_kernel](https://github.com/0thernes/pauli-doily-bridge/blob/47bd84811a8a3a1e840b512aad6d0f34090c1928/lean/PauliDoilyBridge/DoilyContextuality.lean#L237)

### CD-33 · Conditional uniform spectral-gap bounds for periodic spin-one Heisenberg chains

[v1.0.0](https://github.com/LionSR/CertifiedGaps/tree/b5791b74b8c585e717561b543e271a38c656eedb), upstream Lean `v4.36.0-rc1`. See the [porting and licence record](../vendor/CertifiedGaps/PORTING.md).

Periodic even-length spin-one Heisenberg chain with Hamiltonian ∑ⱼ Sⱼ·Sⱼ₊₁ and unit exchange coupling. ThermalMPOInputs assumes spatial moment inequalities of the trace partition function at every β>0 for even lengths ≥ n₀, and both Pₛ(n₀,β₀) and Pτ(2n₀,β₀) ≥ 1−ε₀. Parameters satisfy positive even n₀, β₀>0, 0<ε₀≤1/100, and even L≥n₀. The ground level is nondegenerate and every other level lies strictly above it by more than log(1/(5ε₀))/β₀. Periodic even-length spin-one Heisenberg chain with Hamiltonian ∑ⱼ Sⱼ·Sⱼ₊₁ and unit exchange coupling. ThermalMPOInputs assumes spatial moment inequalities of the trace partition function at every β>0 for even lengths ≥ n₀, and both Pₛ(n₀,β₀) and Pτ(2n₀,β₀) ≥ 1−ε₀. Set n₀=2304, β₀=784 and ε₀=1/100 and require even L≥2304. The ground level is nondegenerate and the first gap is strictly greater than log(20)/784. The spatial moment inequalities and both finite seed bounds are explicit premises. Numerical seed certificates, a transfer-operator construction, and a hypothesis-free spin-one Heisenberg gap are outside the selection. Human scientific review pending.

- [CertifiedGaps.SpinOneHeisenberg.gapGT_of_inputs](https://github.com/LionSR/CertifiedGaps/blob/b5791b74b8c585e717561b543e271a38c656eedb/code/lean/CertifiedGaps/Heisenberg/Gap.lean#L77)
- [CertifiedGaps.SpinOneHeisenberg.gapGT_log_twenty](https://github.com/LionSR/CertifiedGaps/blob/b5791b74b8c585e717561b543e271a38c656eedb/code/lean/CertifiedGaps/Heisenberg/Gap.lean#L93)

### EC-22 · PhysicsPRAudit

[physics-pr-lean-audit](https://github.com/ibarapascal/physics-pr-lean-audit/tree/6ad169cc8b3d4e395cbb0d140307ed7e431e192c), MIT, upstream v4.34.1. Unchanged files, no porting edits.

Selected unchanged from release v1.0.0. Only the declared conversion result is indexed. The upstream module also contains other unselected declarations. The upstream citation and licence records and the PyBaMM BSD-3-Clause notice are retained. The compared functions are the exact-real transcriptions in the selected module. Input concentration c is in mol/m³ and temperature T in kelvin. The SI transcription equals 10⁻⁴ times the reference expression in cm²/s evaluated at c/1000 in mol/L. The Lean equality holds for all real inputs under Lean division semantics. The physical formula comparison excludes the pole T = 229 + 0.005c. Empirical fit accuracy, original-paper correspondence and floating-point runtime behavior are outside this proof. Human scientific review pending.

### QF-43 · YangMillsWilsonDoeblin

[umpolungfish/yang-mills-lean4 v2.0.0](https://github.com/umpolungfish/yang-mills-lean4/tree/6275cf107726736268d2aae09993cdc2188b320f), Apache-2.0, upstream Lean `v4.28.0`. The [port record](../vendor/YangMillsWilsonDoeblin/PORTING.md) documents two source trims and five retained modules. The selected [Wilson transfer theorem](https://github.com/umpolungfish/yang-mills-lean4/blob/6275cf107726736268d2aae09993cdc2188b320f/Imscribing/YangMills/WilsonDoeblinGap4D.lean#L31) is unchanged.

Nonzero N and L on the periodic four-dimensional SU(N) Wilson lattice, β ≥ 0, an inversion-invariant temporal-link probability law with the stated measurability, and a jointly measurable Wilson transfer kernel. The theorem takes a probability law π, λ₀ > 0, a measurable function 0 < c_lo ≤ ψ₀ ≤ c_hi, and exact row normalization of the resulting Doob kernel against π. The complex test function is measurable, bounded and has π-mean zero. One Doob-kernel step reduces the squared L²(π) norm by a factor bounded above by exp(−2ε), with ε = min(1, exp(−21β|Λ₃|)/(λ₀ c_hi²)) > 0 and |Λ₃| the number of spatial sites. The theorem assumes the normalization and positive function bounds. Ground-state existence, an infinite-volume or continuum gap, and a particle mass gap are outside its scope. QF-37 gives strong-coupling Wilson-loop and correlation bounds. Human scientific review pending.

### QF-44 · YangMillsLatticeCoulomb

[Anish Gupta's math v2026.12.15.1](https://github.com/agupta/math/tree/e4990d8d62c644e5e11f04219feffe9de1b7c134), commit `e4990d8d62c644e5e11f04219feffe9de1b7c134`, Apache-2.0 for the original Lean sources (separate terms for the manuscript). The selected subtree pins no upstream Lean toolchain. The selected module `yang-mills-lattice/lean/YangMillsLattice/CoulombEstimates.lean` is byte-identical to the release. See the [import record](../vendor/YangMillsLatticeCoulomb/PORTING.md).

Finite set of oriented edges with source and target maps, quaternion edge fields V and W, a pointwise unit quaternion frame g and relative field u. The gauge energy excess of gu over g for V, and of g over gu for W, are each at least one quarter of the Dirichlet energy of u. The sum of squared quaternion differences of u across the edges is at most four times the sum of squared edge-field differences between V and W. Coercivity for both frames (hypotheses hV and hW) is assumed. The theorem concerns deterministic finite-graph stability. Existence of Coulomb frames, the Wilson measure, transfer estimates and continuum behavior are outside its scope. Human scientific review pending.

- [YangMillsLattice.CoulombEstimates.stability](https://github.com/agupta/math/blob/e4990d8d62c644e5e11f04219feffe9de1b7c134/yang-mills-lattice/lean/YangMillsLattice/CoulombEstimates.lean#L248)

### CD-34 · QuadBBH

[quadirectional-topological-conduit v1.0.0](https://github.com/0thernes/quadirectional-topological-conduit/releases/tag/v1.0.0), commit `426bbc8163b52af4887ea00dcc0c686fa2461a45`, Apache-2.0 proof code, upstream Lean v4.35.0. The selected Lean files are byte-identical to the pinned upstream files.

Finite four-band Gaussian-integer BBH model. Verifies the displayed Clifford matrices, chiral anticommutation, H², a squared-dispersion lower bound for two common-scale rational momentum pairs, and a finite rescaled corner-amplitude recurrence. No computed quadrupole invariant, Hilbert-space spectrum, or derivation of scattering from a waveguide is asserted. Pinned v1.0.0; no source changes. Scientific review pending.

The selected Lean file carries SPDX-License-Identifier: Apache-2.0. The pinned README and NOTICE explicitly assign Apache-2.0 to the code and Lean proofs, and the grant notice in the pinned LICENSE links to the [standard Apache-2.0 text](https://www.apache.org/licenses/LICENSE-2.0). The body of the pinned LICENSE is abbreviated, including its patent and redistribution sections. The upstream file is preserved verbatim alongside its documentation license and notices.

### QD-23 · IncommensurateCut

[incommensurate-cut v5.0.0](https://github.com/tryggth/incommensurate-cut/releases/tag/v5.0.0), commit `eb2802b77a9f27b2275b3022be0b30ef1d95f397`, MIT proof code, upstream Lean v4.33.1. The selected Lean files are byte-identical to the pinned upstream files.

At a finite-dimensional Hermitian Hamiltonian, the Cayley-step cut probability change is given by a midpoint commutator current. Pauli-bounded matrices satisfy a finite cut-flux bound. The midpoint transformation preserves Pauli boundedness, and an explicit two-site hopping example attains the flux capacity. These results concern the prescribed finite coordinate model and one time step. Human scientific review pending.

MIT applies to the selected Lean modules. The pinned LICENSE describes the release content scopes and LICENSE-MIT supplies the proof-code terms.

### QI-79 · QIRMat2

[Qir-Reversing v0.1.2](https://github.com/Iqumnov/Qir-Reversing/releases/tag/v0.1.2), commit `46e4d164c2ec3f9e087de54c580bd7a069668849`, Apache-2.0 proof code, upstream Lean v4.12.0. One file was shortened to the selected Mat2 material.

The selected Mat2 portion of the upstream file concerns exact 2×2 matrix word evaluation in the displayed cyclotomic representation. It gives cancellation under explicit commutation and inverse conditions and the strict or ±1 projective phases of the encoded z-rotation. The catalogue scope is the matrix model. Human scientific review pending.

Apache-2.0 applies to the selected proof source under the pinned LICENSE. The pinned upstream LICENSE is retained verbatim. The accompanying full Apache-2.0 text was obtained from the [Apache Software Foundation](https://www.apache.org/licenses/LICENSE-2.0.txt).

### FL-32 · FivePointHeatStencil

[xiaomi-17t-pro-lab v3.1.0](https://github.com/0thernes/xiaomi-17t-pro-lab/releases/tag/v3.1.0), commit `1d8a87126258fa7691715ed753ee7a4f0609cc28`, MIT proof code, upstream Lean v4.35.0. The selected Lean files are byte-identical to the pinned upstream files.

Single integer-scaled explicit five-point anisotropic heat step. At a uniform input the numerator is D times the constant. With rx,ry≥0 and 2(rx+ry)≤D, the numerator lies between D times the local extrema. Positive D is required for normalized temperature. The scope is one local update. Human scientific review pending.

The MIT grant covers the first-party Lean proof code. The original NOTICE and both third-party attributions preserve the documented scopes.

### QI-80 · CertBoundsSingleton

[certbounds v1.1.0](https://github.com/Brsanch/certbounds/releases/tag/v1.1.0), commit `7543a90a2cc796779363c6bdaf73ea38fd247a19`, MIT proof code, upstream Lean v4.29.0. The selected Lean files are byte-identical to the pinned upstream files.

Trace-symplectic additive stabilizer model, with prime p, extension degree m>0, n sites and positive encoded exponent k≤n. A distance lower bound d implies 2(d−1)≤n−k and rules out distance at least ⌊(n−k)/2⌋+2, giving integer distance ceiling ⌊(n−k)/2⌋+1. The declaration applies to the specified additive-code class at prime-power local dimension, including qubits. QI-26 concerns general qubit codes defined by the Knill–Laflamme conditions. Human scientific review pending.

MIT covers the selected Lean proof code. LICENSE-DATA documents the distinct CC BY 4.0 scope for grid records, data and release assets.

### QF-45 · Eighteen integer numerator identities for regular-gauge BPST curvature

[Hodge Special Vol. III v1.5.0](https://github.com/Aghora-Abraham-Global-LLC/HODGE-SPECIAL-VOL-III-YANG-MILLS-HODGE-STAR-DIVFREE-Lean_Formalization/tree/0d7d60d2215c9d5e7f5666cf41c9c2d4a685fbf32e1d20e7998034519f0afcdf), upstream Lean `v4.36.0`. See the [CC BY 4.0 license](../vendor/HodgeVol3/LICENSE) and the [import record](../vendor/HodgeVol3/PORTING.md). The three selected Lean files retain their original bytes.

Setting: integer arithmetic only. For integer coordinates x₀, …, x₃ and an integer parameter ρ, the definitions give integer ’t Hooft symbol tables ηᵃ₍μν₎, a three-index antisymmetric sign table and, for each gauge component a and index pair μ < ν, a polynomial numerator of the regular-gauge BPST curvature. Conclusion: all 18 numerators (3 gauge components × 6 index pairs) equal −4ηᵃ₍μν₎ρ² identically, including inputs where a prospective rational denominator vanishes. Not derived in Lean: the curvature of a real gauge potential by differentiation, the Yang–Mills equations, finite action, topological charge or a quantum mass gap. The upstream commit pin recorded in vendor/HodgeVol3/PORTING.md and docs/imports.md has 64 hexadecimal characters, not a 40-character Git SHA-1, and is unverified. Human scientific review pending. [Pinned declaration](https://github.com/Aghora-Abraham-Global-LLC/HODGE-SPECIAL-VOL-III-YANG-MILLS-HODGE-STAR-DIVFREE-Lean_Formalization/blob/0d7d60d2215c9d5e7f5666cf41c9c2d4a685fbf32e1d20e7998034519f0afcdf/HodgeVol3/BpstInstanton.lean#L144).

### SM-29 · Rotor bond covariance coefficients

[pc621-v1](https://github.com/eprnn/rotor-bond-covariance/releases/tag/pc621-v1), commit `1c2ef6e872c31f3769dc8e6da7e056b8db073afb`, Apache-2.0 for the proof code, upstream Lean `v4.24.0`. The [port record](../vendor/RotorBondCovariance/PORTING.md) identifies the closure and two Mathlib API adaptations.

Integers n ≥ 2 (dimension) and ℓ ≥ 0 (harmonic degree); rational polynomials and recurrences for the rotor bond covariance coefficients. SM-29.2: the generalized-binomial signed convolution equals a finite expansion with a binomial difference factor. SM-29.1: for p ≥ 1 its degree-p coefficient is nonnegative for every total index t and positive at t = p−1. SM-29.3: on each diagonal the recurrence-defined edge Taylor products are one common positive multiple of the generalized-binomial products. Not covered: identification of these rational coefficients with the physical covariance coefficients (via the analytic spherical-harmonic eigenvalues), the response ordering after summation, and the two-edge-cut Gibbs covariance inequality. Human scientific review pending.

- [PC621Identity.physical_convolution](https://github.com/eprnn/rotor-bond-covariance/blob/1c2ef6e872c31f3769dc8e6da7e056b8db073afb/proof/lean/Bridge.lean#L28)
- [PC621Identity.polynomial_identity](https://github.com/eprnn/rotor-bond-covariance/blob/1c2ef6e872c31f3769dc8e6da7e056b8db073afb/proof/lean/Identity.lean#L241)
- [PC621Weight.physical_weight](https://github.com/eprnn/rotor-bond-covariance/blob/1c2ef6e872c31f3769dc8e6da7e056b8db073afb/proof/lean/Weight.lean#L116)

### FL-05 · GarryNS3D

https://github.com/garrylabs/garry-ultimate-oss/releases/tag/v4.0.0, commit `55a5c1eee87b348f44a0980009f199b2b4e071ea`, MIT, upstream Lean v4.36.0-rc2.

For a spatially unit-periodic classical incompressible Navier-Stokes solution on R^3 with positive viscosity, the specified global C3 spatial and C2 spacetime regularity gives dE/dt = -nu integral |grad u|^2 at t>=0, E being half the unit-cube kinetic integral. This is an identity conditional on an existing smooth solution; no existence or Millennium claim is imported. Human scientific review pending.

All five Lean files are byte-identical to the pinned source. No porting edits. Only LerayEnergyLaw3D is a selected module; the other four are its required transitive imports. Additional declarations in these coarse upstream modules are not catalogue claims.

- `formal_proofs_mathlib/GarryNavierStokesMathlib.lean` → `GarryNavierStokesMathlib.lean`.
- `formal_proofs_mathlib/Real3DVectorCalculus.lean` → `Real3DVectorCalculus.lean`.
- `formal_proofs_mathlib/VorticityEquation3D.lean` → `VorticityEquation3D.lean`.
- `formal_proofs_mathlib/LerayEnergyTorus3D.lean` → `LerayEnergyTorus3D.lean`.
- `formal_proofs_mathlib/LerayEnergyLaw3D.lean` → `LerayEnergyLaw3D.lean`.

### FL-05.2–FL-05.3 · NavierFormal

The [author's public Git tag](https://github.com/itpplasma/navier-formal/tree/public-2026-09-08)
pins commit `a10bbb1a654035359ed2bf5bfc7013fc4dfa8e9a`, Apache-2.0, upstream
Lean and Mathlib v4.34.0-rc2. GitHub records no formal Release for this tag.

The differential and integrated kinetic-energy balances apply to an existing
unforced incompressible classical solution on ℝ³ × [0,T). They assume joint
smoothness on the open slab, continuity at the initial time, velocity and its
time derivative in L², differentiation in L², spatial product integrability
for integration by parts, and interval integrability of the dissipation. The
differential balance holds for 0 < t < T and the integrated balance for
0 < s ≤ t < T. Both identities allow real viscosity with no sign hypothesis
and use the squared Frobenius norm of the velocity gradient. FL-05.1 applies
to a periodic solution with energy over a unit cell. The two settings have
independent proof closures. Human scientific review is pending.

[Selected files, licence and build record](../vendor/NavierFormal/PORTING.md).

### RQ-12 · KineticBalanceDirac

[v1.0.0 at 018a10b093f01f330dcaac408fc08d773e21061f](https://github.com/Dcrr1717/kinetic-balance-pollution/tree/018a10b093f01f330dcaac408fc08d773e21061f). Upstream Lean `v4.33.0`. MIT proof code.

Finite real block matrix H₀ = [[c²I, cK], [cKᵀ, −c²I]] with c > 0 and a supplied orthonormal singular system of K with singular values σ ≥ 0; t = σ/(2c) in each fiber. RQ-12.1: for each of the four trial families, the leakage measured with the spectral projectors of H₀ has a closed form in t. RQ-12.2 and RQ-12.3: when the finite fiber index type ι is nonempty, the positive and negative spectral-projection defects of a single-family trial space equal the maximum over fibers of ℓ√(1−ℓ²), ℓ the fiber leakage. RQ-12.4 and RQ-12.5: the dual-kinetic-balance space has zero projection defect. RQ-12.6: if 0 < t² < 1/2, the anti-balanced compression has a fiber eigenvalue that is not an eigenvalue of H₀. RQ-12.7: the balanced compression's fiber value is at least c². Not covered: interacting and continuum operators, completeness of the singular system and spectral pollution under infinite discretization. Human scientific review pending.

[Selected files, licence and port record](../vendor/KineticBalanceDirac/PORTING.md).

### CD-35 · WindingRidgeLaw

[math-v2.0.2 at e7fc9f08bdc38e39356c507b7872dd2b352dac31](https://github.com/cvaldepenas/winding-metastability/tree/e7fc9f08bdc38e39356c507b7872dd2b352dac31). Upstream Lean `v4.32.0-rc1`. MIT proof code.

Setting: N cosine bonds with angles dᵢ ∈ (−π, π) summing to the winding 2πk (k a natural number), stiffness κ > 0, and a bond i⋆ of maximal |dᵢ|, with m = |d_{i⋆}|. Conclusion: the energy κ Σᵢ(1 − cos dᵢ) is at least κ[(1 − cos m) + (N − 1)(1 − cos((2πk − m)/(N − 1)))] when N ≥ 3 and the residual mean (2πk − m)/(N − 1) lies in [0, 3/4] (CD-35.1). For unit winding k = 1 and N ≥ 10 the residual-mean condition holds automatically, giving the same bound with 2π in place of 2πk (CD-35.2). The bound is static: no dynamics, barrier crossing or persistence times are derived. Human scientific review pending.

[Selected files, licence and port record](../vendor/WindingRidgeLaw/PORTING.md).

### FL-33 · GeometryAdhesiveContact

[Development commit 295ecdd44d85e5facd04bfe4585ef381a85ff0cc](https://github.com/renatosocodato/geometry-resolved-adhesive-contact/tree/295ecdd44d85e5facd04bfe4585ef381a85ff0cc). Upstream Lean `v4.32.0`. MIT proof code.

Setting: a circular profile of radius R > 0 and length L at height h, with gap g(t) = h + R cos t for t ∈ [0, π] and the prescribed contact potential V(g) = kg²/2 − w for g ≤ 0, −w(1 − (g/a)²)² for 0 < g < a (a > 0), and 0 for g ≥ a. Conclusion: minus the h-derivative of the energy 2RL ∫₀^π V(g(t)) dt equals an explicit closed form built from compression and adhesion primitives evaluated at the angles arccos(−h/R) and arccos((a − h)/R). The gap and constitutive law are inputs: no elastic-field solution, parameter calibration or experimental confirmation is claimed. Human scientific review pending.

[Selected files, licence and port record](../vendor/GeometryAdhesiveContact/PORTING.md).

### KN-26 · StatisticalKineticResolution

Setting: a probability measure μ on ℝ concentrated on [0, 1] (a law in compact survival coordinates) whose first and second moments lie within absolute errors e₁ and e₂ of x and x². Conclusion: for every real z and every y ≥ 0, μ({z})·(z − y)² ≤ x² + e₂ − 2y(x − e₁) + y². KN-19, from the same library, relates laws on nonnegative decay rates to laws in these compact survival coordinates; KN-26 neither uses nor proves that relation. Sharpness and recovery of a kinetic distribution are outside its scope. Human scientific review pending.

This selection extends the existing v1.1.0 pin. The source file is byte-identical
to the file at the reviewed predecessor repository commit. See the
[licence, exact patch and source links](../vendor/StatisticalKineticResolution/PORTING.md#kn-26--two-survival-moments).

### DF-25 · mag_hk

Appendix A of [Laestadius and Csirik, arXiv:2610.27294v1](https://arxiv.org/abs/2610.27294v1)
supports the two noninteracting examples. DF-25.1 proves the pointwise angular
comparison for r > 0 and 0 < r a < 1. DF-25.2 assembles the two simple lowest
planar spectral levels and an upper gap from radial form and discrete spectral
data. The analytic data remain explicit hypotheses. The selected module excludes
the two-particle ground-state and current constructions.

The unchanged one-module closure uses the paper-linked author tag v1 and its
pinned commit. The version has no GitHub Release. See the
[exact sources and CC0 scope](../vendor/mag_hk/PORTING.md).

### QI-82 · QuantumLatinSpectrum

[0thernes/quantum-latin-spectrum-frontier v2.1.0](https://github.com/0thernes/quantum-latin-spectrum-frontier/tree/08128d316d8dc82ed840c65ceb394e7d65dc39e5), Apache-2.0 source, upstream Lean v4.35.0. The [selection record](../vendor/QuantumLatinSpectrum/PORTING.md) lists the unchanged source modules. Exact scalar rings with involution in the library's own structures (ExactScalarRing, PositiveDefiniteField, ExactField), not Mathlib classes. QI-82.1: for two complex Hadamard matrices with the same normalization and any permutation, the Schur-product array is a quantum Latin square (orthonormal rows and columns). QI-82.2: over an ExactField, if A and B are maximal-cardinality symmetric idempotent quantum Latin squares of orders n and m (m > 0) and C is a maximal-cardinality quantum Latin square of order m, the block construction is a maximal-cardinality symmetric idempotent quantum Latin square of order nm. QI-82.3: over a positive-definite field there is no symmetric idempotent quantum Latin square of order four. The same two constructions are proved in another formal model (typeclass StarField, no positivity axiom) in the library of QI-83: QuantumLatinDesign phiHadamard_isQLS (QLDF/QuantumLatin.lean:230) and blockTensorMCISQLS_isMCISQLS (QLDF/MCISQLSCrystals.lean:354); they are not mapped. Not covered: classification of cardinality spectra and physical gate realizations. Human scientific review pending.

### QI-83 · QuantumLatinDesign

[0thernes/quantum-latin-design-frontier v1.1.0](https://github.com/0thernes/quantum-latin-design-frontier/tree/3a03efcf921bac63f92228a27906c8b7bbaf8f1e), Apache-2.0 source, upstream Lean v4.35.0. The [selection record](../vendor/QuantumLatinDesign/PORTING.md) lists the unchanged source modules. A commutative field K with involution given by the library's StarField class, which has no positivity axiom. QI-83.1: if A and B are quantum Latin squares of order k+1 whose last row and last column agree up to unit phases, C is a quantum Latin square of order k and D is a punctured orthonormal array of order k+1 in K^k, the bridge array is a quantum Latin square of order 2k+1. QI-83.2: for t with star t = t and t, t−1, t+1, 2t²−t+1 nonzero, the cyclic order-seven construction from (t(t−1), t−1, t(t+1))/(2t²−t+1) is a maximal-cardinality symmetric idempotent quantum Latin square with 28 distinct projective rays. The library also proves the Schur-product and block-product theorems of QI-82.1 and QI-82.2 in this model (phiHadamard_isQLS, QLDF/QuantumLatin.lean:230; blockTensorMCISQLS_isMCISQLS, QLDF/MCISQLSCrystals.lean:354); they are not mapped here. Not covered: the genus computation, completeness of the family, distinctness across parameter values and the cardinality spectrum. Human scientific review pending.

### QI-84 · YbeCircuitAtlas

[0thernes/ybe-perfect-tensor-atlas v1.2.1](https://github.com/0thernes/ybe-perfect-tensor-atlas/tree/2ff4c2e2d2236ebb0325e70f7b5040ff16fd29fc), Apache-2.0 source, upstream Lean v4.35.0. The [selection record](../vendor/YbeCircuitAtlas/PORTING.md) lists the unchanged source modules. Boolean model: each of four symbols is encoded as two bits and a fixed 14-CNOT circuit acts on four bits. QI-84.1: for every pair of symbols the output bits encode the two components of the specified four-state Yang–Baxter map; the circuit equals the explicit Boolean map recorded in the source and is an involution. QI-84.2: on six bits, the 121 and 212 compositions of the circuit on adjacent register pairs agree for all 64 inputs. Not covered: statevector entanglement, perfect-tensor or AME properties and gate-count optimality. Human scientific review pending.

### AC-20 · RelativisticBounds

[Author tag v0.1.0-t4a18](https://github.com/iancenco/relativistic-bounds-lean4/tree/v0.1.0-t4a18), pinned to [0d2be787688b7edc46307d5c854954a5ef4aa461](https://github.com/iancenco/relativistic-bounds-lean4/tree/0d2be787688b7edc46307d5c854954a5ef4aa461). GitHub Release status for this version is absent. Upstream Lean v4.36.0. Code licence MIT.

The pinned source and README describe the selected statements.

Setting: a static, spherically symmetric, horizonless isotropic perfect-fluid star of radius R > 0 and mass M = m(R) > 0 in units G = c = 1, with finitely many density interfaces. Hypotheses: the TOV mass and hydrostatic equations (AC-10) and the first-order Hartle frame-dragging equation hold away from the interfaces; m, p and the Hartle variable Z are continuous across them; regular centre, zero surface pressure, 0 ≤ p ≤ ε, and density ε non-increasing on (0, R]. Conclusions: m(r)/r < 51/125 for every 0 < r ≤ R (AC-20.2), and R³Z_R/(6s_R + 2Z_R) > 4·m(R)³ with s_R = √(1 − 2M/R), the slow-rotation moment of inertia exceeding the Kerr value 4M³ (AC-20.1). The proof of AC-20.1 uses the compactness bound. Not covered: existence of such stars, rotation beyond first order, and density profiles outside these hypotheses. Human scientific review pending.

[Selected files, licence and port record](../vendor/RelativisticBounds/PORTING.md).

### SM-30 · IsingFourthCumulant

[Author tag v0.1.0](https://github.com/tzu-chen/ising-fourth-cumulant/tree/v0.1.0), pinned to [72fbe71bb82d18f455ee4ce9fcbbd3ae7f3aa9f0](https://github.com/tzu-chen/ising-fourth-cumulant/tree/72fbe71bb82d18f455ee4ce9fcbbd3ae7f3aa9f0). GitHub Release status for this version is absent. Upstream Lean v4.35.0. Code licence Apache-2.0.

The pinned README identifies the companion manuscript as *A one-bubble inequality and non-Gaussian limits of the critical three-dimensional Ising model*.

Finite set Λ of sites in a type with decidable equality, free boundary, zero field and real couplings K on unordered pairs of distinct sites of Λ; spins ±1. SM-30.1: for A ⊆ Λ, Σ_σ σ_A exp(Σ_e K_e σ_x σ_y) equals 2^|Λ| times the sum over edge sets F with odd-degree set A of ∏_{e∈F} sinh K_e ∏_{e∉F} cosh K_e. SM-30.2 (first Griffiths inequality): if every K_e ≥ 0 then ⟨σ_A⟩ ≥ 0 for every finite A (the expectation is defined as 0 when A is not contained in Λ). SM-30.2 is the zero-field pair-coupling case of CP-12.1 (GKS-I for multi-spin couplings); CP-12.3 is the uniform-coupling finite-graph version in a nonnegative field. Not covered: critical scaling, cumulant bounds and the infinite-volume limit. Human scientific review pending.

[Selected files, licence and port record](../vendor/IsingFourthCumulant/PORTING.md).

### FL-34 · SemiHamiltonian

[Author tag v0.1.0](https://github.com/siqiliu-tsinghua/semi-hamiltonian/tree/v0.1.0), pinned to [6104ca56a55500bf7ee7bdf4eafa71ad2fdf2c2c](https://github.com/siqiliu-tsinghua/semi-hamiltonian/tree/6104ca56a55500bf7ee7bdf4eafa71ad2fdf2c2c). GitHub Release status for this version is absent. Upstream Lean v4.35.0. Code licence MIT.

The pinned README cites [Tsarev’s generalized hodograph paper](https://doi.org/10.1070/IM1991v037n02ABEH002069) as the mathematical source.

Setting: commutative rings k and R with R a k-algebra, pairwise commuting coordinate derivations Dᵢ on R, and a diagonal system with speeds vᵢ satisfying Dⱼ(vᵢ) = aᵢⱼ(vⱼ − vᵢ), where each difference vⱼ − vᵢ (i ≠ j) is a unit. Conclusion: the system is semi-Hamiltonian, Dₖaᵢⱼ = Dⱼaᵢₖ for all distinct i, j, k (Tsarev's condition), if and only if the mixed-derivative obstruction to commuting speeds vanishes for every choice of test speeds (formal compatibility). The result is algebraic: analytic local existence of commuting flows, solvability by the generalized hodograph method and PDE solutions are outside its scope. Human scientific review pending.

[Selected files, licence and port record](../vendor/SemiHamiltonian/PORTING.md).

### QI-85 · FisherLorentz

[Author tag v2.1.0](https://github.com/bharathsrivats/fisher-lorentz-formalization/tree/v2.1.0), pinned to [4acd3dd6c6a5d8c3bdb406e536eeda0f47a9f353](https://github.com/bharathsrivats/fisher-lorentz-formalization/tree/4acd3dd6c6a5d8c3bdb406e536eeda0f47a9f353). GitHub Release status for this version is absent. Upstream Lean v4.33.0. Code licence Apache-2.0.

The source header cites [Srivats’s qubit information-geometry paper](https://doi.org/10.3390/quantum8030068).

Binary measurement with outcome probabilities (1±V)/2, −1 < V < 1. QI-85.1: the score-form Fisher information with respect to V equals 1/(1−V²), the squared Lorentz factor (Eqs. (1)-(2) of the cited paper). QI-85.2: with radial Beltrami–Klein distance artanh r and radial Bures distance arcsin(r)/2 at r = 1−2ε, for every real M there is ε in (0, 1/2) at which the Beltrami–Klein distance is at least M and the Bures distance is at most π/4. The uniform Bures bound for every r is the separate lemma FisherLorentz.buresDist_le_pi_div_four (ThirdLaw.lean:28), not mapped. Not covered: cooling dynamics, resource costs and a third-law unattainability theorem. Human scientific review pending.

[Selected files, licence and port record](../vendor/FisherLorentz/PORTING.md).

### QF-46 · BalabanDimockFiniteLattice

[Author tag v1.0.0](https://github.com/lluiseriksson/balaban-dimock-finite-lattice-v2/tree/v1.0.0), pinned to [26bf8a67a866cb4f05ae1934de6ba4f58cdbdcec](https://github.com/lluiseriksson/balaban-dimock-finite-lattice-v2/tree/26bf8a67a866cb4f05ae1934de6ba4f58cdbdcec). GitHub Release status for this version is absent. Upstream Lean v4.36.0. Code licence MIT.

The tag v1.0.0 contains [companion manuscript version 2](https://airr.science/papers/ARR-2026-5FCQWZC9RM9TF9DV/) and Lake package version 2.0.0. The upstream licence manifest assigns MIT to Lean code and CC BY to the manuscript.

Setting: a finite two-dimensional rectangle of plaquettes with oriented scalar link fields A over the specified ordered field, and the additive gauge transform A(e) ↦ A(e) + g(head e) − g(tail e) by vertex scalars g. Conclusions: every oriented plaquette sum is unchanged by the gauge transform (QF-46.1), and the explicit axial gauge built along the spanning tree of all vertical links and the bottom row of horizontal links makes all those tree links zero (QF-46.2). This is the additive (Abelian) analogue of the SU(N) plaquette covariance in QF-41. Not covered: continuum gauge theory, non-Abelian dynamics and quantum measures. Human scientific review pending.

[Selected files, licence and port record](../vendor/BalabanDimockFiniteLattice/PORTING.md).

### QF-47 · SU2ThreeCube

[Author tag v1.0.0](https://github.com/lluiseriksson/su2-three-cube-spectral-curvature-lean4/tree/v1.0.0), pinned to [844335db6580169d58d30cf666e0ce13ba6ae7c6](https://github.com/lluiseriksson/su2-three-cube-spectral-curvature-lean4/tree/844335db6580169d58d30cf666e0ce13ba6ae7c6). GitHub Release status for this version is absent. Upstream Lean v4.36.0. Code licence MIT.

[Author companion manuscript ARR-2026-4A9TXTTCS18BWV2A](https://github.com/lluiseriksson/su2-three-cube-spectral-curvature-lean4/blob/844335db6580169d58d30cf666e0ce13ba6ae7c6/CITATION.cff).

Setting: six unit-quaternion (SU(2)) links a, …, f in the hexagon model of the three-cube, with link cost 1 − ⟨x, y⟩ (real inner product), face cost S_f the sum of the six cyclically adjacent link costs, and equatorial cost S_h the three opposite-link costs plus 1 − Re W for the hexagon holonomy W. Conclusions: S_h ≤ 2S_f + 2(√(S_f/3))³ (QF-47.1), and globally S_h ≤ (8/3)S_f and S_h ≤ 2S_f + 2 (QF-47.2). QF-48 proves linear and cubic-envelope bounds for U(N) matrix links in a separate formal model. These are finite deterministic group inequalities: no continuum, probabilistic or mass-gap result is selected. Human scientific review pending.

[Selected files, licence and port record](../vendor/SU2ThreeCube/PORTING.md).

### QF-48 · SUNThreeCube

[Author tag v1.0.0](https://github.com/lluiseriksson/sun-qcd-three-cube-constants-lean4/tree/v1.0.0), pinned to [3dffe75ca6ce83e910742ba7acd473d0de1eabb9](https://github.com/lluiseriksson/sun-qcd-three-cube-constants-lean4/tree/3dffe75ca6ce83e910742ba7acd473d0de1eabb9). GitHub Release status for this version is absent. Upstream Lean v4.36.0. Code licence MIT.

[Author companion manuscript ARR-2026-211HGS5FG89JF8SQ](https://github.com/lluiseriksson/sun-qcd-three-cube-constants-lean4/blob/3dffe75ca6ce83e910742ba7acd473d0de1eabb9/CITATION.cff).

Setting: six links a, …, f in the unitary group U(N) of complex N × N matrices on a finite index type, with unnormalized link cost N − Re tr(xy*), and face cost S_f and equatorial cost S_h formed as in QF-47 (with N − Re tr W for the holonomy). Conclusions: 3S_h ≤ 8S_f for all such links (QF-48.1); and if k ≥ 0 and each of the six adjacent link differences x satisfies ‖xx*‖ ≤ k‖x‖² in the Frobenius norm, then S_h − 2S_f ≤ k·(2/(3√3))·S_f·√S_f (QF-48.2). SU(N) links are a special case; no determinant-one statement, exact SU(3) optimum or mass-gap result is selected. QF-47 gives the unit-quaternion bounds in a separate formal model. Through unit quaternions ≅ SU(2) ⊂ U(2), QF-47 is the N = 2 case after rescaling costs by 2 (QF-48.1 gives the (8/3)S_f half of QF-47.2, and QF-48.2 with k = 1/√2 gives QF-47.1); this identification is not formalized, so no generalizes link is recorded. Human scientific review pending.

[Selected files, licence and port record](../vendor/SUNThreeCube/PORTING.md).

### QF-49 · LgtGaugeIncidence

https://github.com/lluiseriksson/lgt-recoverability-wilson-2d-v2/releases/tag/v1.0.0; commit `76ef37360bb436b67e0b930548168c6221a6da20`; MIT.

Selected source `lean/LgtRecoverabilityWilsonV2.lean` copied unchanged to `LgtRecoverabilityWilsonV2.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

Explicit natural-number link bitmasks for 3x2 and 4x2 square-lattice tori. Every star/plaquette overlap has even parity, and XORs of all stars or all plaquettes vanish. On the 4x2 torus the two supplied flux-loop masks Φx, Φy have even overlap with every plaquette, and four column masks are pairwise disjoint and cover the 16 links. These are finite F2 incidence certificates. No operator-algebra identification, recovery-length or confinement theorem is asserted. The same file's uncatalogued cert_ladder_4x1_exact_incidence (line 272) checks star/plaquette parity and the global Gauss identity on the open 4x1 ladder of QF-52.3; QF-52 gives incidence certificates on open patches. CD-25 (toric code on an L x L torus) is the operator theory whose star/plaquette commutation these bit checks mirror on two non-square tori. Human scientific review pending.

### QM-23, GR-34 · NestedFlow

Real amplitude exponent, phase and potential on real time and three Cartesian spatial coordinates, with nonzero λ and supplied first time and first and second diagonal spatial derivatives. The selected identity relates the Schrödinger residual of the given exponential wavefunction to the continuity residual and to the Hamilton–Jacobi residual, whose potential term includes the Bohm quantum potential Q = −(λ²/2)∇²√n/√n of the density n. Its squared norm equals the defined positive density. The scope is the supplied polar representation and excludes nodal wavefunctions and a global phase construction. For a supplied pointwise real scaling U, time increment dt, real parameter c and three spatial increments dx, the specified static interval and the optical interval with refractive index exp(2U) vanish on the same increments. The result concerns squared interval algebra. Propagation equations and metric dynamics lie outside this model. Human scientific review pending.

[Author tag v0.1.0](https://github.com/davidtswanson903/nested-flow-equations-deposit/tree/v0.1.0) · [Selected files, licence and pinned commit](../vendor/NestedFlow/PORTING.md).

### QF-50 · GravBootstrap

A finite list of states has real mass squared at least one, even natural-number spin and nonnegative spectral weight. The bounds concern g₀ and g₂ defined by the specified finite sums. A continuum dispersion representation and bounds on all gravitational ultraviolet completions lie outside the proven result. Not covered: the further bounds of the same vendored module, namely g₂ ≥ 0 (g2_nonneg), positivity and the hierarchy of g₄ and g₆, the Hankel moment inequalities g₂² ≤ g₀g₄ and g₄² ≤ g₂g₆, and the null-constraint bounds on g₃ and g₅, are not mapped. Human scientific review pending.

[Author tag v2.0](https://github.com/tin0d0/grav-smatrix-bootstrap-lean/tree/v2.0) · [Selected files, licence and pinned commit](../vendor/GravBootstrap/PORTING.md).

### QI-86 · CGLMPBounds

For d ≥ 2, the parties each have two inputs and outcomes in ZMod d. QI-86.1 bounds the CGLMP score of a Bell-local table by two. QI-86.2 shows that the explicit Fourier-phase table for the d-dimensional maximally entangled state has the stated secant-sum score, strictly above two. Its affine mixture with the uniform table exceeds two exactly when the Fourier-table weight is above two divided by that score. The mixture is probabilistic for weights in [0, 1]. Quantum optimality and rigidity are outside this selection. For d = 2 the inequality reduces to one facet of CHSH (cf. QI-04), with no formal link between the Lean statements. Human scientific review pending.

[Author tag v1.0](https://github.com/physical-superintelligence/oqp-batch-2026/tree/v1.0) · [Selected files, licence and pinned commit](../vendor/CGLMPBounds/PORTING.md).

### CP-29 · DobrushinIsingState

Strictly positive weights on finitely many binary spins give a finite conditional expectation by summing over the internal spins. The Gibbs tower identity holds for this kernel. A separate square Ising witness checks integer weights 3 per agreeing edge and 2 per disagreeing edge, partition sum 626, zero unnormalized magnetization and diagonal unnormalized correlation 50. Infinite-volume DLR uniqueness lies outside this selection; it is the subject of CP-13 (Dobrushin uniqueness). CP-02 treats the finite Lenz–Ising model with exponential Boltzmann weights on an arbitrary finite graph in a separate formal model. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/dobrushin-ising-quasilocal-state-v2/tree/v1.0.0) · [Selected files, licence and pinned commit](../vendor/DobrushinIsingState/PORTING.md).

### CP-30 · IsingSliceOSGap

For a symmetric slice kernel, nonzero slice weights and nonzero scaling, a bulk Gibbs sum equals a transfer-power expression. The two-state bond form for diagonal a and off-diagonal b has a negative antisymmetric witness when a < b and is positive semidefinite when a + b ≥ 0 and b ≤ a (a sufficient condition). Human scientific review pending.

[Author tag v1.0.1](https://github.com/lluiseriksson/ising-slice-os-gap-lean-v2/tree/v1.0.1) · [Selected files, licence and pinned commit](../vendor/IsingSliceOSGap/PORTING.md).

### CP-30 · IsingStripOSGap

Slice and strip use separate finite algebraic models. The strip site-reflection self-pairing is nonnegative for nonnegative central weights and, for positive central weights, vanishes exactly when the weighted half-configuration collapse is zero. No relationship between the model implementations or unconditional transfer gap is established by these declarations. SM-23 gives transfer-power identities for integer-weight Potts chains and a two-leg Ising ladder in another formal model. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/ising-strip-os-gap-v2/tree/v1.0.0) · [Selected files, licence and pinned commit](../vendor/IsingStripOSGap/PORTING.md).

### QF-51 · LatticeGaugeBlockCoercivity

For two components periodic in both lattice coordinates, over the upstream ordered-field interface, the two-dimensional sum of curl and shifted divergence squares equals the total sum of forward component-gradient squares. In one dimension, the block sum of the L-step (telescoped) forward difference of the gauge function, times the supplied normalization factor, equals the coarse difference of the normalized block sums of neighbouring blocks. Uniform operator coercivity in other dimensions and resolvent estimates lie outside the selection. Human scientific review pending.

[Author tag v1.0.1](https://github.com/lluiseriksson/lattice-gauge-block-coercivity-v2/tree/v1.0.1) · [Selected files, licence and pinned commit](../vendor/LatticeGaugeBlockCoercivity/PORTING.md).

### QF-52 · Z2OpenGaugeIncidence

[lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2 v1.0.0](https://github.com/lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2/tree/f868891ba3b9b09abac8f2627b6c9cade63cef88), MIT, upstream Lean v4.36.0. Finite F₂ incidence model on two open Z₂ lattice patches with four plaquettes each, so sixteen plaquette assignments: the 2×2 patch (twelve links, nine vertices) and the 4×1 open ladder (thirteen links, ten vertices). The link mask of an assignment is the XOR of the boundaries of the chosen plaquettes. On both patches every one of the sixteen link masks has even parity at every vertex star, so it satisfies the Z₂ Gauss law, and distinct plaquette assignments give distinct link masks. On the 2×2 patch, choosing all four plaquettes cancels the four interior links and leaves exactly the eight outer perimeter links. The proofs do not construct Wilson expectations, recoverability, a string tension, or a general cycle-space isomorphism. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2/tree/v1.0.0) · [Selected files, licence and pinned commit](../vendor/Z2OpenGaugeIncidence/PORTING.md).

QF-52.4 selects the general local incidence result from a second source. Horizontal and vertical links are represented by their natural-number coordinates. For a vertex and an elementary plaquette of an open rectangular square lattice, the shared-link count defined by these endpoint incidences is zero or two. Human scientific review pending. This declaration formalizes the incidence condition for Pauli star–plaquette commutation. The operators and their commutator are outside its statement.

[Selected declaration](https://github.com/lluiseriksson/z2-lgt-cmi-recoverability-v2/blob/3a2ace951eaf46ae98709b32b9e3ab9208156b24/lean/Z2LgtCmiV2.lean#L107) · [Licence and pinned source](../vendor/Z2RectGaugeIncidence/PORTING.md).

### CD-36 · PairMotion

[interaction-controlled-pair-dynamics](https://github.com/zhineos/interaction-controlled-pair-dynamics/tree/1bf5e3dc775af08cf6ba701c262d127800dba56d), Apache-2.0, upstream v4.35.0. Paper-cited author tag v1.0.0 at this commit, archived at https://zenodo.org/records/24863709. Unchanged files, no porting edits.

For s ≥ 0 and η > 0, assume d(0)=0, a norm-contracting P, a real linear isometry T, normalized ψ, the driven evolution d′=A d+((u−v)/η)T(Pψ), and an isometric inverse evolution R′=−R A with interval integrable transformed source. Then ‖d(s)‖≤(s/η)|u−v|. The model-specific identification of d, the generator and the hypotheses is external; no molecular endpoint or spectral claim is proved. Human scientific review pending.

### QD-24 · DaviesTwoLevelBalance

[lluiseriksson/rate-inheritance-davies-tfim-v2 v1.0.1](https://github.com/lluiseriksson/rate-inheritance-davies-tfim-v2/tree/1a0e79e08753d01b2d7fec4f9b394ae550c7b53f), MIT, upstream Lean v4.36.0. Two-by-two matrices over the upstream file's own exact rationals (integer pairs modulo cross-multiplication), with transpose as adjoint and the two elementary jump matrices as lowering and raising operators. If γ₊p₁ = γ₋p₀, the Schrödinger dissipator annihilates diag(p₀,p₁). If γ₊s₁² = γ₋s₀², the Heisenberg dissipator is symmetric for the transpose-based KMS bilinear form with weights s₀, s₁. If γ₊s₁ = w s₀ and γ₋s₀ = w s₁, minus that form of O against the dissipated O equals one half of w times the summed weighted squared norms of the commutators of O with the two jumps. The balance equations are explicit assumptions. Not established: nonnegativity of p₀, p₁, the weights or the rates, normalization of diag(p₀,p₁) to a Gibbs state, nonnegativity of the Dirichlet form, complete positivity of the generated semigroup, the spin-chain model and convergence estimates. QD-18 gives weighted-commutator identities for general finite Davies blocks over an abstract field. QD-24.3 is mathematically the two-level case of QD-18.2 (L the lowering matrix, r = s₀/s₁), proved independently over a different scalar type. Human scientific review pending.

### SM-31 · CDFTPlanarNull

https://github.com/prttt26/cDFT_kWDA_release/releases/tag/Zenodo; commit `a155ba812edd67f61c32bf2074c71d707deccb10`; Apache-2.0.

Selected source `theory/cDFT_Lean/CDFT/WdaPlanarNull.lean` copied unchanged to `CDFT/WdaPlanarNull.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

The mixed-minor symbol x_i y_j - x_j y_i vanishes for collinear wave vectors and its squared-minor sum equals p²q² on two orthogonal coordinate waves. Integrable compactly supported line derivatives have zero weighted product-measure projection when the weight is constant along the line and the product is integrable. Six explicit two-dimensional Fourier modes have twelve closing ordered triads, each with unit absolute signed area. These are algebraic and integration certificates used for classical-density-functional kernel null directions. No full functional non-identifiability, adsorption prediction or numerical solver validation is asserted. Human scientific review pending.

### PP-28 · N2GaugeClassification

[leonardo-rastelli/N2LagrangianGaugeTheoriesClassification v1.0](https://github.com/leonardo-rastelli/N2LagrangianGaugeTheoriesClassification/tree/3d638de1772cea16c6c4a9e111aa32e2c72282bf), Apache-2.0, upstream Lean v4.35.0. Vanishing encoded one-loop beta coefficient holds exactly when all representations are among the fundamental and adjoint and the multiplicities are one full adjoint or eight fundamental halves. The theorem classifies the encoded one-loop index-balance predicate. It takes the index contribution formulas as the model and does not construct the quantum field theory or derive a continuum beta function. Human scientific review pending.

### QI-87 · CovariantQECGeometry

Two explicitly specified four-qubit codewords, |0011⟩ + |1100⟩ and |0101⟩ + |1010⟩, have coefficients 0 or 1 and squared norm two. For every erased site s and all codeword labels x, y, the unnormalized one-qubit reduced matrix Tr over the other three qubits of |A_x⟩⟨A_y| equals δ_xy times the 2×2 identity, which is the Knill–Laflamme condition for correcting the erasure of any single qubit. Both codewords lie in the code space of the [[4,2,2]] stabilizers XXXX and ZZZZ whose generator certificate is QI-88.1; that membership is not itself formalized. A bridge to the complex-Hilbert-space recovery construction in QI-15 lies outside this result. Human scientific review pending.

[Author tag v1.0.2](https://github.com/lluiseriksson/covariant-qec-geometry/tree/v1.0.2) · [Source selection and licence](../vendor/CovariantQECGeometry/PORTING.md).

### QA-30 · BlockDiffusionCore

Finite square matrices over Gaussian integers and an arbitrary partition of the coordinate indices. The double-commutator expression equals the signed jump formula after pinching. For Hermitian H the defined quadratic form is nonnegative on block-diagonal X, and singleton blocks give an exact weighted graph Laplacian on diagonal entries. Complex-matrix extension, complete positivity and convergence of a diffusion limit lie outside this selection. Human scientific review pending.

[Author tag v1.0.8](https://github.com/lluiseriksson/noncommuting-block-quantum-diffusion-v2/tree/v1.0.8) · [Source selection and licence](../vendor/BlockDiffusionCore/PORTING.md).

### QI-88 · QuantumWassersteinQEC

Two explicit families of generators given by binary X and Z bitmasks. Their symplectic pairings give commutation of the generators and nonzero syndromes for the tested error weights. The certificates concern the named generator families. Code dimensions, exact minimum-distance upper bounds, and Wasserstein metric relations lie outside this selection. QI-87 checks the Knill–Laflamme single-erasure condition for two explicit codewords in the code space of the QI-88.1 generators XXXX and ZZZZ; that membership is not formalized. Human scientific review pending.

[Author tag v1.0.2](https://github.com/lluiseriksson/quantum-wasserstein-qec-geometry/tree/v1.0.2) · [Source selection and licence](../vendor/QuantumWassersteinQEC/PORTING.md).

### AM-33 · PassiveQuantumFilter

A symmetric 2×2 quadratic response with integer coefficients and arbitrary integer scale D. Four specified calibration actions and two directional passivity tests force the response to be the constant D times the identity. The result concerns the polynomial response and these samples. A spectral noise model or a universal claim about passive quantum architectures lies outside the selected declaration. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/passive-quantum-decoherence-architecture-v2/tree/v1.0.0) · [Source selection and licence](../vendor/PassiveQuantumFilter/PORTING.md).

### SM-32 · YangMillsSpectral

https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/physical-strip120-2026-12-15; commit `ef28dbe6e54c48acb3a530d656b5e7e2d7183989`; MIT.

Selected source `math_tools/lean/YMTools.lean` copied unchanged to `YMTools.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

A finite list of nonnegative rational excited spectral weights and a single vacuum of weight one. With the vacuum term included, the traces satisfy (1 + Σx²)³ ≤ (1 + Σx)²(1 + Σx⁴). If every excited weight is at most one, the finite Gibbs purity (1 + Σx²)/(1 + Σx)² is at most the vacuum probability 1/(1 + Σx). All moments use the same finite list. This selection proves finite rational spectral inequalities; no Wilson gauge construction, Yang-Mills mass gap, continuum or volume-uniform estimate is asserted. Human scientific review pending.

### QD-25 · CrossedProductKrylovHorizons

Entries lie in the source encoding of complex rationals. The square matrices D and H commute and B is symmetric under transpose. Odd weighted moments Tr(D B D ad_H^(2m+1)(B)) vanish and all orders are invariant under joint transposition of D and H. The result also gives real-vector quadratic power invariance and an explicit σᵧ complex-vector witness with squared norm two. A physical Gibbs weight, Hermiticity, normalization, the continuum KMS condition and gravitational interpretation remain outside the statement. Human scientific review pending.

[Author tag v1.1.0](https://github.com/jounih/crossed-product-krylov-horizons/tree/v1.1.0) · [Source selection and licence](../vendor/CrossedProductKrylovHorizons/PORTING.md).

### QI-89 · StabRankH3

The exact complex amplitudes of three copies of the explicitly defined H₃ qutrit state agree with a linear combination of four explicitly defined arrays. Two use quadratic phases on the full three-qutrit basis and two have product-state supports. A general formal stabilizer predicate and an exact rank lower bound remain outside this declaration. Human scientific review pending.

[Author tag v0.1.1](https://github.com/unitaryfoundation/stabrank/tree/v0.1.1) · [Source selection and licence](../vendor/StabRankH3/PORTING.md).

### QA-31 · IrreducibleHealingDaviesPhaseRicci

For arbitrary two-by-two matrices L and X and scalar c over the Gaussian integers, shifting the single jump L to L+cI adds a term to the doubled Heisenberg dissipator. The specified commutator correction cancels it exactly. The identity is stated for twice the dissipator, to avoid fractions, and for a single jump operator in two dimensions. Generator classification, Davies curvature and phase transitions remain outside the statement. The general GKSL generator form is the subject of QA-13, which is not used here. Human scientific review pending.

[Author tag v1.0.2](https://github.com/lluiseriksson/irreducible-healing-davies-phase-ricci/tree/v1.0.2) · [Source selection and licence](../vendor/IrreducibleHealingDaviesPhaseRicci/PORTING.md).

### CD-37 · GaugeTwistedQMC

The selected declarations concern two explicitly given six-by-six matrices. The integer-scaled C₄ π-flux block has the displayed eigenvector and formal eigenvalue 4+2√2 in ℤ[√2]. The twice-scaled centered K₄ chiral block over Gaussian integers is Hermitian, changes sign under entrywise complex conjugation followed by conjugation by the antipodal matrix, has squared trace moment 24, and satisfies M³=12M with M nonzero. A derivation of these blocks from a full spin Hilbert space, variational comparisons and optimization over flux choices remain outside the selection. Human scientific review pending.

[Author tag v1.0.1](https://github.com/lluiseriksson/gauge-twisted-quantum-max-cut/tree/v1.0.1) · [Source selection and licence](../vendor/GaugeTwistedQMC/PORTING.md).

### CD-38 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. For complex coupling J, the uniform spin-½ Heisenberg triangle H = J(S_A·S_B + S_B·S_C + S_A·S_C) on the eight-dimensional product basis has four displayed unnormalized quartet vectors with eigenvalue 3J/4 and four displayed doublet vectors with eigenvalue −3J/4; for real J the matrix is Hermitian. The fully polarized quartet vector is the N = 3 triangle instance of the polarized eigenstate in CD-01, whose Hamiltonian −J Σ S_i·S_j has the opposite sign convention (energy −3J/4 there). The eight vectors are not shown to be linearly independent or to span the space, so these eigenvector equations do not by themselves give the full spectrum or the quartet–doublet gap. Human scientific review pending.

[Source selection and licence](../vendor/LoomSciPhys/PORTING.md).

### SS-15 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. The open SSH chain has 2M+2 sites, edge sites 0 and 2M+1 and M interior dimers, with intracell hopping v=0 and intercell hopping w. For w ≠ 0, every single-particle zero mode, and every zero mode in the one-particle Fock sector, vanishes on both sites of each interior dimer. For any w, an occupation-basis state in which each interior dimer is either fully occupied or empty, with arbitrary edge occupations, is annihilated by the second-quantized Hamiltonian. The claims apply at v=0. They do not classify the full many-body kernel, extend to nonzero intracell hopping, or establish a topological phase invariant. SS-14 checks one explicit nine-site SSH zero mode with nonzero alternating hoppings, and CD-15 gives the discrete Zak phase of the periodic SSH band. Human scientific review pending.

### QF-53 · WeylGauge

https://github.com/weyl-lang/weyl/releases/tag/v0.1.0; commit `c6e0d7632c664ba91b89ec7a86df673dc195435a`; MIT.

Selected source `lean/WeylLib/Gauge.lean` copied unchanged to `WeylLib/Gauge.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

Finite group labels on a finite edge set, over a commutative scalar ring. Oriented incident-edge lists and plaquette paths are explicit lattice inputs. A simple vertex incidence and a path closed relative to that vertex imply its gauge-transformation matrix commutes with the trivial-holonomy projector. Gauge transformations at vertices with disjoint outgoing lists and disjoint incoming lists commute. Two trivial-holonomy projectors commute. These are operator identities on configuration-indexed finite matrices. QF-49 gives finite F₂ bitmask incidence certificates in a separate model. For G = ℤ₂ these identities give the commuting-stabilizer half of the toric code (CD-25). QF-41 proves the same holonomy-conjugation mechanism for SU(N) plaquette holonomies. No full toric-code spectrum, ground-space degeneracy, dynamics or continuum gauge field is asserted. Human scientific review pending.

### QF-54 · ConstLinkSU2

One real unit quaternion is assigned to each of D lattice directions, the same link in that direction at every site. For D ≥ 2 the half-sum of shifted staple squared norms equals a polynomial in the quaternion moment invariants. For D ≥ 3 a prescribed combination of the averaged plaquette scalar part, skew-hexagon sum and shifted staples equals an explicit polynomial in R, E, det M and the pair sum sumRC (ConstLinkSU2AllD.lean:548). The selection covers exact finite-direction holonomy identities. Upstream also proves that this polynomial is nonnegative and identifies its zeros, for real variables obeying stated moment inequalities (ConstLinkSU2AllD.lean:865, :969, :1412, :1425), but no upstream result derives those inequalities from quaternion links, so the positivity and zero dichotomy are not selected. General lattice fields, the upstream rank dichotomy and continuum gauge theory are outside its scope. QF-47 bounds hexagon costs of unit-quaternion links on the three-cube in a separate formal model. Human scientific review pending.

[Author tag v1.0.5](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/tree/v1.0.5) · [Source selection and licence](../vendor/ConstLinkSU2/PORTING.md).

### QD-26 · ChiralWeylWitness

For the explicit traceless skew-Hermitian three-by-three matrix and eight Weyl displacement matrices encoded over Eisenstein integers, the theorem checks displacement orthogonality and matches scaled commutator trace entries to a supplied Hermitian eight-by-eight table with zero diagonal. This selection concerns the encoded finite commutator only. It does not link the table to GKSL curvature or assert a spectral bound. Human scientific review pending.

[Author tag v1.0.2](https://github.com/lluiseriksson/chiral-curvature-rectification-weyl-heisenberg-sylvester-jacobi/tree/v1.0.2) · [Source selection and licence](../vendor/ChiralWeylWitness/PORTING.md).

### QI-90 · FiveQubitPauliWitness

The concrete 32-component integer ket is built from the all-zero basis vector by four unnormalized factors of the form I + P for the specified Pauli strings. The certificate computes squared norm 16 and zero expectations for every enumerated weight-one or weight-two Pauli string with zero or two Y factors. Odd-Y cases, reduced density matrices, an absolutely maximally entangled state and a Hamiltonian rounding guarantee remain outside its scope. QI-88 gives commutation and syndrome certificates for explicit four- and five-qubit stabilizer generators in a separate bitmask model. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/klocal-psd-spin-flip-rounding/tree/v1.0.0) · [Source selection and licence](../vendor/FiveQubitPauliWitness/PORTING.md).

### CM-36 · ProofMotion

https://github.com/sarveshkapre/ProofMotion/tree/cf6341620d770421f5987b672010bfb508efb27c, MIT, release v0.1.0, upstream Lean4.15.0. Selected eight-module Isochrony dependency closure; compatibility edits by GPT-6.1 Sol medium are recorded in vendor/ProofMotion/PORTING.md. Rational three-dimensional guide endpoints and a uniform field g. The system is valid when the guide list is nonempty and every guide has nonzero displacement d from start to stop, positive field projection g·d and nonnegative radius; e is a rational with e >= 0. All starting displacements lie on the sphere centered at -e*g/4 through the origin iff each guide's arrival time equals sqrt(e). The arrival time is the model's closed form t² = 2|d|²/(g·d) (Kernel.lean:27), not derived from equations of motion. Each guide may have its own translated stop. The motion is the released-from-rest projected-acceleration straight-guide model with a perfectly inelastic catch; friction, collisions between guides, arbitrary constraints and interaction forces are not covered. Human scientific review pending.

### NE-28 · FepStationaryCurrent

[FEP_Formal v2.1.0](https://github.com/ActiveInferenceInstitute/fep_formal/tree/96bf714d91c088e79b9dea54af0f9151f70de64f), upstream Lean v4.35.0. Copyright (c) 2026 Daniel Ari Friedman. Maintained by the Active Inference Institute. The selected software files are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original licence and citation metadata are retained.

[Attribution and extraction record](../vendor/FepStationaryCurrent/PORTING.md). For finite rate generators, a full-support law gives an exact edge-current expression in terms of its law-weighted circulation component. For every stationary law, the current has zero divergence at each node. The uniform law on an explicitly oriented three-cycle is stationary with nonzero circulation. The identities are for finite continuous-time Markov rate matrices. They do not construct a continuum diffusion, prove a continuum Helmholtz–Ao decomposition, or establish an empirical free-energy principle. NE-14 treats the entropy production of the same kind of finite master equation, which vanishes exactly under detailed balance, and KN-25 decomposes nonnegative reaction-graph circulations into directed cycle fluxes; neither is used here. Human scientific review pending.

### QA-32 · SupportLeakageSSH

[support-leakage-ssh-quantum-maintenance-v2](https://github.com/lluiseriksson/support-leakage-ssh-quantum-maintenance-v2/tree/1b34698cc8ae7763d76c8e397892b155501ded6a), MIT, upstream v4.36.0. Unchanged files, no porting edits.

For finite matrices over a linearly ordered field, Q is symmetric idempotent, rho=R R^T, and Q rho=rho Q=0. The trace of Q times the GKLS generator equals the sum of gamma times the squared entrywise norm of Q L R. Nonnegative rates imply nonnegative instantaneous leakage. If the rates are nonnegative, R Rinv=P and P R=R, zero leakage is equivalent to Q L P=0 for every positive-rate channel. The generator is written with real transposes and the identities are instantaneous. Not covered: the complex-Hermitian GKLS generator and finite-time invariance. The GKLS form itself is the subject of QA-13, which is not used here. Human scientific review pending.

[Source selection and licence](../vendor/SupportLeakageSSH/PORTING.md).

### CP-31 · PerronSliceVacuum

[perron-coupled-slice-vacuum-v2](https://github.com/lluiseriksson/perron-coupled-slice-vacuum-v2/tree/d1223fd7154757a663ab02069a6e8ec5df0b235e), MIT, upstream v4.36.0. Unchanged files, no porting edits.

The finite two-spin Hamming kernel is symmetric with constant row sum, while unequal source weights break row-sum constancy. Explicit two- and three-spin vectors satisfy the selected eigenvalue equations. These statements concern the specified finite kernels and do not establish a full spectrum, a general gap, a reflection-positivity theorem, or an infinite-volume limit. The vendored file also proves general Collatz–Wielandt and Perron uniqueness, simplicity, dominance and monotonicity theorems for positive finite matrices (lines 564–1015); they are not mapped here. Human scientific review pending.

[Source selection and licence](../vendor/PerronSliceVacuum/PORTING.md).

### QF-55 · EfronSteinPolymerB6

The 16 configurations have four binary links, weight (1 + u·s₁s₂s₃s₄)/16, and coefficients in the upstream bundled ordered field. The selected results compute the variance and sum of averaged single-link conditional variances for one link, a coupled one-link and three-link observable, and the plaquette loop. The selection is confined to this plaquette and these observables. Human scientific review pending.

[Author tag v1.0.0](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/tree/v1.0.0) · [Source selection and licence](../vendor/EfronSteinPolymerB6/PORTING.md).

### QI-91 · SpinAlignment

https://github.com/Steve11ex/compatible-spin-alignment/tree/83ebc86e8da0b02e2aec902b83914976d8cd87f6, MIT, release v1.0. Eight unchanged modules under upstream lean/; selected paper_symmetric, paper_replacement, paper_one_body and paper_two_body. Q is a qubit density matrix, P is an explicitly supplied pure projector onto a maximal-eigenvalue eigenspace of Q, and rho is an arbitrary three-qubit density matrix. For arbitrary nonnegative real a,b,c,d, a*T0(Q)+b*T1(rho,Q)+c*T2(rho,Q)+d*rho is spectrally majorized by the same expression with rho=P tensor P tensor P. T1 and T2 sum over the one-site and two-site marginals with Q on complementary sites. QI-91.1 is stated for unnormalized nonnegative weights. The normalized replacement-channel corollary is proved upstream as paper_replacement (QI-91.2): for 0≤q≤1, three tensor copies of X ↦ qX+(1−q)Tr(X)Q send every three-qubit state to an output majorized by the output on P⊗P⊗P. QI-91.3 is the one-body case for independent qubit states A,B,C on a common background Q, and QI-91.4 the weighted two-body case with site-dependent qubit backgrounds, each with its own dominant projector. Human scientific review pending.

### QI-92 · QECLean

The [toric-code distance declaration](https://github.com/QECLean/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Codes/Toric/Distance.lean#L43) extends the same Apache-2.0 QECLean v0.2.0 source already used for QI-38. The exact source and transitive modules passed Atlas Lean elaboration and the named axiom audit. A square periodic lattice of integer side L≥2 and the source edge-indexed toric stabilizer code, encoding two logical qubits in 2L² physical qubits. The code has distance L. Every nontrivial logical Pauli of positive weight has weight at least L, and the explicit horizontal X loop attains L. The result concerns distance of the specified stabilizer code. It does not prove Hamiltonian ground-energy degeneracy, dynamical or thermal stability, or a continuum limit. QECLean also proves StabilizerCode.finrank_codespace (codespace dimension 2^k) and defines toricStabilizerCode with k = 2; these are a candidate for importing CD-25 and are not selected here. Human scientific review pending.

### QF-56 · YangMillsTorusPeriodicity

[consensusframework/yang-mills-mass-gap zenodo-v62](https://github.com/consensusframework/yang-mills-mass-gap/tree/57893cf2d46ef7b8c58b569c0cdc87171638f3fa), Apache-2.0 source, upstream Lean v4.15.0. The [port record](../vendor/YangMillsTorusPeriodicity/PORTING.md) lists the eight selected and dependency modules. The setting is a group with a measurable space, a link measure, a real-valued function on the group, a real inverse coupling β, and a finite periodic four-dimensional lattice of nonzero integer extent N. The source predicate requires an exponential bound at every translation count k, with a prefactor for each loop, site and direction. The predicate is equivalent to having positive exponent and vanishing quantified connected correlations. A positive zero-translation loop autocorrelation rules it out at every exponent. This is the source predicate at fixed extent and arbitrary translation count. Transfer spectra, infinite-volume clustering and continuum existence are outside this result. QF-37's strong-coupling clustering bounds correlations by the torus distance between supports, a different predicate from the all-translation-count decay ruled out here. Human scientific review pending.

### EL-42 · PaulTrap3D

[paul-trap-3d-harmonic-lattice](https://github.com/ivan-fr/paul-trap-3d-harmonic-lattice/tree/128bbf7c1e41916c95986ce5d9046b05de2f0c88), MIT, upstream v4.36.0. Unchanged files, no porting edits.

The specified real quartic D4h RF spatial potential has zero Laplacian: its first and diagonal second partial derivatives are derived as Mathlib HasDerivAt statements (EL-42.5–EL-42.10) and the diagonal second derivatives sum to zero. The Cross-5, Octa-7 and Crown-13 parameter choices give the listed nondegenerate critical sites with the stated radius bounds. These are explicit witnesses, not exhaustive counts or a proof of Floquet stability, electrode synthesis, or ion transport. The off-diagonal Hessian entries hessXY, hessXZ and hessYZ (ReconfigurableD4h.lean lines 66–68) are encoded polynomials, not derived from the potential. Not covered: a derivation of the mixed second partial derivatives, so the nondegeneracy of the critical sites rests on encoded Hessian entries. Human scientific review pending.

[Source selection and licence](../vendor/PaulTrap3D/PORTING.md).

### QI-93 · PetzCurvature

https://github.com/Charmooo/PetzCurvature/tree/6240ddbef9f35a1aae6c833cb764a3cda4222d4a, Apache-2.0, v1.0.0. Eight unchanged modules, selected PetzCurvature.scalarCurvature_bkmChart_eq_hs. Let rho be a complex matrix indexed by a finite type with decidable equality, positive definite and of trace one. The scalar curvature at zero in the Kubo–Mori chart on the traceless Hermitian tangent space equals the sum of bkmHs(λᵢ,λⱼ,λₖ) over all ordered triples of eigenvalues minus the diagonal terms bkmHs(λᵢ,λᵢ,λᵢ), plus (n²−1)(n²−2)/4, where n is the matrix dimension. Here bkmHs is the cyclic average of an explicit summand built from the first and second divided differences of the logarithm; it is Dittmann's function hs and agrees with his closed form in logarithms at pairwise distinct arguments. Repeated eigenvalues are allowed. This selection covers the closed form. Curvature monotonicity under spectral majorization requires additional results. Human scientific review pending.

### GR-35 · KerrRecoil

[kerr-recoil](https://github.com/tommac/kerr-recoil/tree/db76e8a8b480a573c34985836006141bfeab7c96), MIT, upstream v4.35.0. Unchanged files, no porting edits.

The finite component model subtracts a prescribed emitted null momentum and takes zero emitted angular momentum in the selected spin identity. The energy bounds assume the explicit polynomial subextremality condition for the remnant. The selection concerns recoil kinematics and does not construct an emitted spectrum or dynamical spacetime. The recoil mass identity GR-35.1 is a single-emission case of the four-momentum conservation kinematics in SR-13. Human scientific review pending.

[Source selection and licence](../vendor/KerrRecoil/PORTING.md).

### GR-36 · SemiclassicalBackreaction

[semiclassical-backreaction](https://github.com/tommac/semiclassical-backreaction/tree/ed230aeb97873526e0d52139d1b4ee0f3cd21b53), MIT, upstream v4.35.0. Unchanged files, no porting edits.

The selected equalities operate over a commutative ring. The scalar junction constraints on shell radius, mass, interior/exterior masses, boost factors, accelerations and pressure terms are given hypotheses. The mathematical statements do not construct a solution to the shell ODE or prove backreaction, a bounce or horizon avoidance. Human scientific review pending.

[Source selection and licence](../vendor/SemiclassicalBackreaction/PORTING.md).

### QI-94 · FSDDiscrimination

https://github.com/FSD-roedgaard/fsd-research/tree/0374dd45f23959222b0469d307cbab23ee851732, v1.4.0. Seventeen modules of original MIT-licensed Lean code. Seven compatibility changes are recorded in PORTING.md. Selected WordDecisions.attainedDual, Recovery.projectiveThreshold and MeasurementGeometry.optimalPOVM. A finite label set and finite Hilbert-space index, a family A of complex positive semidefinite matrices with total trace one, and a complete positive operator valued measurement M assumed to maximize the sum of the real traces of M(x)A(x). The Jordan-symmetrized Lagrange operator Y = (1/2)∑ₓ(M(x)A(x)+A(x)M(x)) dominates each A(x) in positive semidefinite order and its trace equals the attained score. For nonempty label and index types, if the aggregate matrix ∑ₓA(x) lies above λI in positive semidefinite order and twice the error 1−score(M) is strictly below λ, each effect of M is idempotent. QI-94.1 and QI-94.2 take a supplied global optimum. QI-94.3 shows that one exists: for a nonempty label set and any family of complex matrices, some POVM attains the maximum score, by compactness of the set of Kraus families. Human scientific review pending.

### QD-27 · KrylovJacobiChain

https://github.com/LeoLam233/krylov-purification-comparisons/tree/3186316e940728b765d468bcd42c7137e64f8d82, v0.2.0, MIT. One module, with the matrix-exponential compatibility edit in PORTING.md. The Hermitian three-site Jacobi generator has zero diagonal and real neighbouring couplings √μ and √(1−μ). Starting from site zero, unitary evolution under this generator at any real time t has mean site index μ sin²(t)+8μ(1−μ)sin⁴(t/2) for 0≤μ≤1, including zero-coupling endpoints. With z,c in [0,1], the spreads at μS=(1−√(1−z))(1−c)/2, μK=z(1−c)/(1+z), and μI=(1−zc)/2 are nondecreasing in the displayed order for every t. The identification with physical-qubit Krylov constructions and the general finite-dimensional factor-two comparison require further results. Human scientific review pending.

### QI-95 · SuperchannelOrderTwo

https://github.com/vimohr/superchannel-amortization/tree/9d6cfe0792e13e38967901812fc72d63e897ca18, v1.0.1, MIT. Thirty-five modules with recorded compatibility edits. Selected main_at_two and regular_alpha2. At geometric Rényi order α=2, for physical superchannels with positive finite slot and system dimensions, the reference-stabilized ordinary and amortized divergences coincide in EReal. Both quantities optimize over positive finite inserted references. The ordinary definition uses one joint CPTP insertion and a joint input density. The amortized definition uses a pair of joint insertions and subtracts a finite real channel-amortized cost, with external state references in channel-amortized terms. Under comb support inclusion, the value y is finite, is the same ordinary supremum restricted to inserted-reference dimension c·a·b, and 2ʸ is the least upper bound of the specified pairing of Tr_D(J₁ J₂⁺ J₁) with feasible testers. The supported case permits a singular second comb. Both declarations are proved only at the single order α=2; the collapse at any other Rényi order is not proved here. The source file calls itself a registration candidate derived from an unaccepted critic-written draft and submitted for independent review. Human scientific review pending.

### QM-10.5 · BrockianBlochSphere

`QC.bloch_sphere_bijection` from Christopher Brock's [Brockian Mathematics release `corpus-2026-08-18`](https://github.com/primaryhosting/brockian-mathematics/releases/tag/corpus-2026-08-18) at `990b7af54325994760f2794dd728368ad79197ce` proves that normalized two-amplitude complex vectors modulo unit global phase biject with the real unit 2-sphere. Its second coordinate `2 Im(a conj(b))` reverses the second axis relative to FormalChem's Pauli convention in QM-10.4. The imported MIT-licensed source credits the Aristotle theorem prover (Harmonic). See [the porting record](../vendor/BrockianBlochSphere/PORTING.md) for the exact upstream file and parser edit. Human scientific review is pending.

### QM-01 and QA-09 · AxQMLib measurement

[AxQMLib](https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6), Apache-2.0. These declarations use the existing pinned sources and Lake libraries. See the [porting record](../vendor/AxQMLib/PORTING.md).

QM-01.16 gives the mixed-state Born probability of an orthonormal-basis outcome. QM-01.17 gives the trace expansion over the eigenvectors of a symmetric operator. Atlas QM-35 reuses the AxQMLib basis-fiber measurement and rank-one probability formula to group the mixed-state weights by distinct eigenvalues. It relates the grouped probabilities to spectral block traces and the grouped expectation to the observable trace expectation.

QA-09.4 gives the trace probability for an arbitrary orthogonal projector in the binary measurement consisting of that projector and its complement. QA-09.6 verifies the projective measurement built from labeled blocks of an orthonormal basis. QA-09.7 gives the Born probability as the trace of the outcome operation for each member of a finite complete measurement family. QA-09.5 gives the normalized posterior when the probability is nonzero. For projective measurements these apply with the operation PᵢρPᵢ. The claim applies to the finite projective scope. Human scientific review is pending.

### GravityInLean · selected import

[Upstream](https://github.com/flujo-app/gravity-in-lean/tree/3b816ead3db8356b670d27c81983aa645b386c39). GR-10.3 proves the time-dependent diagonal areal-chart vacuum characterization. GR-10.4 additionally constructs an increasing time relabelling to Schwarzschild for positive clock and radial coefficients in the exterior. The starting chart is assumed. The broader coordinate-independent theorem is not selected. See [porting record](../vendor/GravityInLean/PORTING.md). Human scientific review pending.

### LSIWindowedDoob · selected import

[Upstream](https://github.com/lluiseriksson/lsi-windowed-doob-transfer-v2/tree/093b33d8677d649f46ba9f737164fc760cc26e3d). CP-32.1 is the four-configuration two-spin weighted-square identity. It does not derive conditional expectations or an infinite-volume result. See [porting record](../vendor/LSIWindowedDoob/PORTING.md). CP-32.2 and CP-32.3 come from the already vendored [EfronSteinPolymerB6](../vendor/EfronSteinPolymerB6/PORTING.md) module ConditionalB6Closure: closed forms of the two-spin Ising variance and Efron–Stein sum for −1≤τ≤1, and the sharp constant 1/(1−τ) for 0≤τ<1. Human scientific review pending.

### QI-96 · QuantumProver

[Upstream](https://github.com/math-ysics/quantum_prover/tree/27d3996dd9f9574811f695159c2cca6a995fef2f) and [selected declaration](https://github.com/math-ysics/quantum_prover/blob/27d3996dd9f9574811f695159c2cca6a995fef2f/lean/QuantumProver/InformationTheory/IsotropicFormation/Additivity.lean#L1155). The selected two finite complex isotropic factors have independent local dimensions at least two and Bell fidelities in [0,1]. The formation of their product across the grouped Alice–Bob partition equals the sum of their formations. Formation is the infimum of the mean reduced-state von Neumann entropy over finite pure-state ensembles of the input density matrix, with entropy in nats. The statement covers two factors. Arbitrary tensor powers, regularized entanglement cost and the Werner-state results are outside this selection. See the [licence and compatibility edit](../vendor/QuantumProver/PORTING.md). Human scientific review pending.

### QI-97 · QuantumInformationStructures

The [fixed public export](https://github.com/quantum-atlas-ai/quantum-information-structures/tree/c54b84ed6e50c8940b06a2a4586acf1a0f828123) gives a four-dimensional rational local certificate with base matrix diag(1/3, 1/3, 1/3, 0). For the specified derivatives, the two displayed SLDs solve their respective SLD equations and commute. The symmetrized SLD trace formula evaluates to the 2×2 identity. The scope is the given finite matrices. Constructing a positive semidefinite state family, proving attainability by a measurement, and classifying general multiparameter models are outside it. See the [source selection and port](../vendor/QuantumInformationStructures/PORTING.md). Human scientific review pending.

### QF-15 · Hilbert6

Three declarations from [the pinned wedge modular theory module](https://github.com/hilbert6/hilbert6/blob/55a95a5601becacd418cd8d382593e004fbf8a29/Hilbert6/AQFT/HaagKastler/BisognanoWichmann.lean)
treat a covariant vacuum representation of a Haag–Kastler net in 3+1 dimensions.
With a cyclic and separating wedge vacuum and positive energy along the closed
future cone, the modular flow acts on translations by the wedge boost at
rapidity −2πt, and modular conjugation acts on translations by wedge reflection.
The right-wedge modular flow factors into a geometric boost and a strongly
continuous unitary group that preserves the right-wedge algebra. Under the
additional assumption of geometric modular action on each diamond algebra,
this group preserves all those local algebras and the vacuum. Triviality of
the group, the original Wightman-field version, wedge duality and human
scientific review remain open for this admission. See the
[scope and porting record](../vendor/hilbert6/PORTING.md).

### QF-12.8–11 · AQFTLean

The [fixed public source](https://github.com/Deicyde/aqft-lean/tree/94dc7b2ba40cb197085daca2fd1a9a8433186326) treats Einstein causality
for nets of relatively compact open regions with local subalgebras of a given
ambient C*-algebra. The selection gives the relative commutant characterization,
empty-region commutation, and the geometric and net-level equivalences with
the positive-displacement-square criterion in Minkowski spacetime. Hilbert6's
diamond net uses different region and algebra data. The comparison of the two
net models and human scientific review are pending. See the
[scope and provenance record](../vendor/AQFTLean/PORTING.md).

### NE-29 · CallensBGK

[OpenAI-NSE-Epistemic-Audit v5.8.0](https://github.com/xaviercallens/OpenAI-NSE-Epistemic-Audit/releases/tag/v5.8.0), commit `0000a7d2d1332e1c1753c893cee28f67b41126d3`. One unchanged CC BY 4.0 module, `NonlinearBGKEntropy.lean`. [Attribution and source selection](../vendor/CallensBGK/PORTING.md).

Positive populations on a finite velocity set and strictly positive weights. A supplied exponential equilibrium shares mass and each component of momentum with the population. It minimizes the weighted H functional H = Σ f log(f/w), which is minus the entropy, on this positive moment slice, and affine relaxation toward it with parameter in [0,1] does not increase H. Energy is not constrained separately; appending |v_i|² as an extra coordinate of v gives the mass-momentum-energy version. Equilibrium existence, uniqueness, streaming, and the continuum Boltzmann collision operator are outside these statements. Human scientific review pending.

### SM-33 · DynamicTheoryFEP

[Dynamic-Theory-FEP](https://github.com/dsteele3141/Dynamic-Theory-FEP) author tag v1, commit `1f8d731939c61f949c67d4ed330676aa0202e736`. One unchanged MIT module, `GibbsVariationalContinuous.lean`. [Selected source, license and verification](../vendor/DynamicTheoryFEP/PORTING.md). For a probability measure μ absolutely continuous with respect to a σ-finite reference measure ρ, assume E and the log likelihood ratio against ρ are μ-integrable and exp(−E/T) is ρ-integrable. At nonzero T the free energy decomposes as −T log Z plus T times relative entropy against the Gibbs tilt. For T > 0 and nonzero ρ, −T log Z is a lower bound and equality holds exactly at the Gibbs measure. This supplies the σ-finite-reference-measure classical version alongside the finite cases of SM-02. It does not establish a dynamical or empirical free-energy principle. Human scientific review pending.

### PP-12.5–6 · GaugeGapLean

[Anomaly Forge at the fixed upstream commit](https://github.com/XioAISolutions/gaugegap-foundry/tree/8e558e30f240bd8f6972f0ced69dfca4df2781df) extends PP-12 with a conditional rational calculation for a single fermion generation. With zero right-handed-neutrino hypercharge, the three Yukawa charge relations and the vanishing mixed weak and gravitational coefficients force the division-free relations in PP-12.5 and suffice for the four local coefficients in PP-12.6 to vanish. The color parameter is rational, and individual charges are fixed by the Higgs hypercharge when the parameter is nonzero. The [porting record](../vendor/GaugeGapLean/PORTING.md) gives the three retained modules and scope. Human scientific review is pending.

### RQ-13 · DynamicTheoryGRSM

[Selected source, license and verification](../vendor/DynamicTheoryGRSM/PORTING.md). Upstream context: the source formalizes parts of Williams' Dynamic Theory, a non-standard five-dimensional proposal; the declarations imported here are standard Clifford-algebra and polynomial identities and do not test that theory. Over a ring, the assumed four α elements and β square to one and anticommute pairwise. The constructed γs satisfy the Clifford relations for signature (+,−,−,−,−). For four mutually commuting momentum elements that commute with α and β, the normalized Hamiltonian squares to Σᵢ pᵢ²+1. A separate theorem supplies an 8×8 complex matrix realization, built by doubling a 4×4 two-qubit Pauli realization. The complex 5×5 antisymmetric spin and field arrays are entered by hand from free commuting scalars; the spin array is not computed from the γs. Their contraction is a polynomial identity that gives explicit magnetic, electric and fifth-coordinate terms, and no gyromagnetic factor is derived (contrast RQ-05). The declarations supply identities within the specified algebraic models. Derivation from thermodynamics, recovery of GR or the Standard Model, and empirical magnetic-moment predictions remain outside the formalization. Human scientific review pending.

### QI-98 · MonochromaticQuantumGraphs

[monochromatic-quantum-graphs-lean](https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/tree/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675), Apache-2.0, upstream Lean v4.33.0-rc1 (standalone edition). Atlas imports [QuantumLean.eqSystem_no_solution_ge6_ge3_int](https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean4web/QuantumGraphAllEvenLean4Web.lean#L6793). For even N ≥ 6 and D ≥ 3, assign integer weights to edges of the complete graph, indexed by one colour at each endpoint. For each vertex colouring, sum the products of compatible edge weights over perfect matchings. No weights make these amplitudes equal to one for constant colourings and zero for all others. This is the normalized integer-coefficient case of the postselected photonic GHZ graph model. With integer coefficients, requiring the constant-colouring amplitudes to equal exactly one is a genuine restriction: over the complex numbers a common nonzero amplitude could be rescaled to one, over the integers it cannot. Odd N is trivial because the complete graph then has no perfect matchings; N = 4 and D = 2 are not covered. Real or complex coefficients and the physical derivation from optical dynamics lie outside this declaration. The proof reduces the colour set to three and the coefficients modulo two, then contracts to the six-vertex contradiction. The selected module includes CNF/LRAT data checked during elaboration. Human scientific review is pending.

[krenn-conjecture](https://github.com/rrajasek95/krenn-conjecture/tree/56f495ae11cf4729e6173477cb25afff7342c8cf), Apache-2.0, upstream Lean v4.35.0. QI-98.2 imports [MonochromaticQuantumGraph.eqSystem_no_solution_ge6_ge3](https://github.com/rrajasek95/krenn-conjecture/blob/56f495ae11cf4729e6173477cb25afff7342c8cf/formal/all-orders/Solution.lean#L61). It excludes arbitrary complex endpoint-coloured edge weights for every even N ≥ 6 and D ≥ 3 with the same exact normalized amplitudes. Restricting to three colours is sufficient. The trinary proof combines the algebraic restrictions on permissible edge weights with a three-perfect-matching obstruction. The declaration concerns the perfect-matching model for exact postselected pair-source GHZ preparation. Optical dynamics, approximate preparation, and additional resources are outside its scope. [Porting record](../vendor/KrennGu/PORTING.md). Human scientific review is pending.

### QA-33 · GravityLedger

[Fixed public source](https://github.com/dicipler-pixel/gravity-ledger-lean/blob/885932f0afc78daf4daad993ba475b24812b39f1/GravityOverlap.lean#L51)
and [selection and licence](../vendor/GravityLedger/PORTING.md). Upstream
context: the source is Jeromie Beasley's gravity-ledger-lean repository; the
selected module is finite-dimensional linear algebra and states that it makes no
spacetime or field-equation claims, and the repository's separate Gravity.lean
module is not selected. Given a path of
finite complex matrices that is entrywise differentiable at zero, assume
idempotence and a trace whose real part is k at zero and near zero. Idempotents
need not be Hermitian, so oblique projection paths are allowed. Then the punctured limit of
(Re Tr(P(0) P(t)) − k)/t² is −Re Tr(D²)/2 for entrywise derivative D. For a
rank-one Hermitian path this is the Fubini–Study fidelity expansion
|⟨ψ₀|ψ_t⟩|² = 1 − g_FS t² + o(t²), which is not a separate declaration. CD-15.2
instead treats a discrete phase invariant of occupied projectors, while QI-85
concerns radial distance contrasts. Local rank constancy and gravitational
field equations lie outside the result. Human scientific review is pending.

### GR-37.1 · GravityScreening

The [selected Lorentz-signature theorem](https://github.com/stalex444/gravity-screening-mechanism/blob/e12402845f5cec5bb89f9f99b36b87b5dea24002/GravityScreening/LorentzPauliFierzSymbol.lean#L183)
fixes the coefficient ratios of the given five-term massless spin-two symbol
on four-dimensional Minkowski space under the Ward identity and formal
self-adjointness. The overall normalization is free. This pattern is the
Fourier symbol of the linearized Einstein operator (the massless Fierz–Pauli
operator); Lorentz covariance, locality, the two-derivative order and parity
evenness enter through the five-term ansatz in the definition. The theorem is
the coefficient-algebra step of its uniqueness argument in one direction; the
converse is not selected. GR-15 (Lovelock's theorem) is the full nonlinear
uniqueness statement for the Einstein tensor. Upstream context: the source is a
single-author repository proposing a gravity screening mechanism; the imported
content is standard coefficient algebra. The import retains its
three-file dependency closure after removing unrelated model code. The
physical screening mechanism lies outside the theorem. See the
[porting record](../vendor/GravityScreening/PORTING.md). Human scientific
review is pending.

### QF-57 · NonAbelianEnvelope4D

Upstream context: the source belongs to L. Eriksson's unreviewed author series (no peer-reviewed paper recorded), the same series as QF-47, QF-48 and QF-54; their 'gap' is a lower bound on an averaged cost defect, not a spectral or mass gap, and retained upstream docstrings that state physics claims are not formalized. The index type is finite and the edge and path variables are unitary complex matrices. Twelve links induce six shortest-path variables and the prescribed plaquette and equator products. The sum-of-squares identity controls the two cube deficits. A four-cell shares six plaquettes among four corner cubes. Its weighted defect bound excludes simultaneous saturation on all four cubes for positive matrix rank. All four equators equal to −I force commuting corner plaquettes with P02 = −P01P12. If signed and commuting triangle relations hold at every increasing triple of a vertex, both as hypotheses, the plaquettes form a commuting cocycle P_ij = −w_i* w_j; chaining QF-57.5 into these hypotheses is not formalized. Saturation of both cube bounds forces P01² − P01 + I = 0, with an even-rank obstruction in the determinant-one case. QF-48.1 already records the linear three-cube bound on the same six-path cost model. The selection concerns local deterministic identities and constraints. The upstream averaged floor bounds, periodic-lattice arguments and explicit crystals are outside its scope. Human scientific review pending. [Pinned upstream](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/tree/db7c9829856c9db2b517e03758010df5493fd930) · [Porting](../vendor/NonAbelianEnvelope4D/PORTING.md)

### QF-58 · AllDNonAbelianEnvelope

Upstream context: the source belongs to L. Eriksson's unreviewed author series (no peer-reviewed paper recorded), the same series as QF-47, QF-48 and QF-54; their 'gap' is a lower bound on an averaged cost defect, not a spectral or mass gap, and retained upstream docstrings that state physics claims are not formalized. At one vertex take unitary matrices P indexed by ordered direction pairs, unitary matrices W indexed by ordered triples, a distinguished direction a and real shifts c and λ. For b and b′ distinct and different from a, let W(a,b,b′) = P(a,b′) P(b,b′)⁻¹ P(a,b)⁻¹; this equator relation only defines W. The inequality bounds the shifted vertex sum by plaquette traces and Frobenius residuals of W + λI. It reuses the cost and Frobenius definitions of QF-57 (Envelope4D.Core). Lattice average bounds, optimizing λ and any global spectral floor are outside the selection. Human scientific review pending. [Pinned upstream](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/tree/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa) · [Porting](../vendor/AllDNonAbelianEnvelope/PORTING.md)

### QF-59 · AllDNonAbelianEnvelope

Upstream context: the source belongs to L. Eriksson's unreviewed author series (no peer-reviewed paper recorded), the same series as QF-47, QF-48 and QF-54; their 'gap' is a lower bound on an averaged cost defect, not a spectral or mass gap, and retained upstream docstrings that state physics claims are not formalized. For twelve Boolean edge signs on one unit cube, plaquette and equator signs are XORs and a negative sign contributes cost 2. The four equator costs sum to at most twice the six face costs. Equality occurs for flat faces or one opposite frustrated pair. For a four-cell boundary with arbitrary Boolean plaquette flux, imposing the corresponding face predicate on all eight boundary three-cubes leaves ten plane-constant patterns. Requiring one frustrated opposite face pair on every boundary cube leaves the three disjoint plane pairs. This concerns prescribed local flux predicates. It includes no periodic torus realization or global sharp floor. Here the four-cell is the eight-cube boundary ∂[0,1]⁴ and saturation in QF-59.4 means Sh = 8 = 2Sf on each cube, whereas QF-57.4 concerns four corner cubes at one vertex with Sh = 8N and 3Sh = 8Sf; that condition cannot hold for a Z₂ cube, so these patterns do not contradict QF-57.4. On Z₂ links the bound Sh ≤ 2Sf (QF-59.1) is sharper than QF-48.1's 3Sh ≤ 8Sf. QF-34 concerns real linear cochains, and QF-49 and QF-52 concern separate square-lattice incidence models. Human scientific review pending. [Pinned upstream](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/tree/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa) · [Porting](../vendor/AllDNonAbelianEnvelope/PORTING.md)

### QF-41.4–QF-41.5 · GravityWilsonHolonomy

[StevenHrovat/gravity `d6-full`](https://github.com/StevenHrovat/gravity/tree/eac8371b16fbb7cab3f97c3c9721b2c660db8506), Apache-2.0, upstream Lean v4.34.0 for the formal subproject. The [port record](../vendor/GravityWilsonHolonomy/PORTING.md) lists the two unmodified modules. An oriented chain of forward or backward links on `Fin d → ZMod N` has group-valued holonomy that transforms at its endpoints. Given a monoid homomorphism to finite complex matrices, the real trace is gauge invariant on closed chains. The Lean statements allow arbitrary natural dimensions and extent parameters, including the integer-coordinate convention at `N = 0`. These identities concern deterministic lattice variables. The `YangMillsTorusPeriodicity` library of QF-56 has related four-dimensional results with a path given by directions from a start site and Wilson observables formed using any real class function. Human scientific review pending.

### GR-38 · QuantGrav

[Michael Basala's QuantGrav source](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/tree/dde5da5271694de9c5e31b7a017e3efd7264011f) uses Lean and Mathlib v4.37.0-rc1. The pinned software is MIT. Its equations refer to [Chandrasekaran's first preprint version](https://arxiv.org/abs/2611.34924v1). Upstream context: QuantGrav is a critical formalization of Chandrasekaran's unrefereed preprint (arXiv:2611.34924v1). GR-40 is a sibling entry from the same preprint, and GR-39 a sibling from an independent author's draft in the same null-cone programme. No spacetime or null-cone geometry is defined; the diamond is a Hilbert space carrying supplied spectral families. GR-38.1 assumes a complete complex Hilbert space with the supplied DiamondSetup of clock and area spectral families and AreaBoundAt at the stated clock cutoff. Finite-dimensionality of the clock projection range is equivalent to a uniform bound on sums of squared area-projection norms over its finite orthonormal families. Under AreaBoundAt each such sum equals the family size, so the criterion reduces to: finite-dimensional if and only if orthonormal families have bounded size. Upstream concludes that the preprint's condition and its finite-dimension conclusion are one statement. GR-38.2 is a no-go counterexample: it exhibits open gluing for the identity on an infinite-dimensional complex Hilbert space with a Hilbert basis, while the closed partial traces are unbounded. Open gluing holds for every bounded operator, so it cannot bound partial traces. GR-38.3 assumes a uniformly positive squared-norm lower bound for the cut map. In the infinite-dimensional case it assumes arbitrarily large finite orthonormal cuts with a uniform negative response margin and a uniform lower bound on their modeled closed amplitudes. These hypotheses imply finite-dimensionality. That cut hypothesis is the upstream author's own (H3c, not stated in the preprint) and cannot hold in infinite dimension, so it is equivalent to the conclusion; the cut response Δ is a free real number. The formalization takes the spectral families, area bound and closed-cut inputs as hypotheses. Human scientific review pending. See the [selection and verification record](../vendor/QuantGrav/PORTING.md).

### GR-39 · NullConeCornerClock

[Shashank Chaurasia's independent null-cone analysis](https://github.com/shankch/null-cone-gravity-finiteness/tree/162cd57abb7e53d94b74db96c8f9699277074760) pins Lean v4.36.0 for the formal subproject. Upstream context: an individual author's draft analysis in the null-cone quantum-gravity programme of Chandrasekaran's unrefereed preprint (arXiv:2611.34924v1); GR-38 and GR-40 are sibling entries formalized from that preprint. The draft's trace-formula, Paley–Wiener and Chernoff steps are not formalized. No cell, corner or clock object is defined in Lean. The four results are elementary inequalities on finite families of nonnegative reals tᵢ or naturals mᵢ: t ≤ √t on [0,1], Cauchy–Schwarz for the total, √m ≤ m for m ≥ 1, and equality for 0/1 values. Upstream's finite angular-cell model motivates the normalized clock condition Σ tᵢ ≤ Σ √tᵢ on nonnegative real cell areas. The condition includes the unit box and confines the total area to at most the number of cells. In the integer-area variant the right side is multiplied by a given constant c. For 0 ≤ c < 1 only the zero configuration satisfies the bound. Every zero-or-one configuration attains equality at c = 1. The clock inequalities and the choice of cell spectra are given as hypotheses, not derived. The selected results concern the allowed configurations at fixed finite resolution. Human scientific review pending. The [source selection and verification record](../vendor/NullConeCornerClock/PORTING.md) records the MIT-licensed Lean file.

### GR-40 · Chandrasekaran2026

[OpenPhysicsForum's pinned conditional formalization](https://github.com/OpenPhysicsForum/null-cone-QG/tree/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5), Apache-2.0, upstream Lean v4.36.0. Upstream context: this is the upstream's conditional formalization, attributed to S. Pasterski, of arguments motivated by Chandrasekaran's unrefereed preprint (arXiv:2611.34924v1); the theorems are not statements from the preprint. GR-38 is a sibling entry from the same preprint, and GR-39 a sibling from an independent author's draft in the same null-cone programme. No causal-diamond geometry is defined; the statements concern an arbitrary complex Hilbert space or subspace. Boundary exchange is the inequality τ(a†bb†a) ≤ τ(a†a)τ(b†b) for a positive functional τ, and the focusing budget is a weighted Rayleigh-quotient bound. The boundary-exchange criterion (GR-40.1) assumes a positive functional on bounded operators of a complete complex Hilbert space, the exchange inequality, nonzero weight on every unit rank-one projection, and the operator lower bound exp(−s*) I ≤ C. It gives finite dimension and dim ≤ exp(s*) Re τ(C). The proof gives dim ≤ Re τ(1); C enters only through monotonicity, Re τ(1) ≤ exp(s*) Re τ(C). The independent focusing criterion (GR-40.2 and GR-40.3, the spectral-counting part) uses a Hilbert basis indexed by finitely supported occupation numbers, strictly positive mode costs with finitely many modes costing at most Q*, and a summable basis-weighted budget at most Q* times squared norm for every vector in the chosen subspace. This subspace has finite dimension bounded by the number of admitted occupations. The selected theorems assume these algebraic and spectral inputs. Human scientific review pending. The [porting record](../vendor/Chandrasekaran2026/PORTING.md) records the Mathlib Parseval reuse and the Atlas Physlib dependency.

### CP-13 · GibbsMeasure

Georgii Theorem (8.7), in infinite volume. For configurations S → E over an arbitrary site type S and a nonempty standard Borel spin space E, a quasilocal specification with a uniform bound c < 1 on the row sums of its single-site interdependence matrix admits exactly one compatible Gibbs probability measure. Each coefficient takes the supremum of half total variation between the single-site laws when only the indicated boundary coordinate changes. Human scientific review pending.

[Pinned v4.34.1 source](https://github.com/or4nge19/GibbsMeasure/tree/0be14fa913f7bbf29b27d72b104148430bb6e70d) · [Selected files, licence and toolchain edits](../vendor/GibbsMeasure/PORTING.md).

The vendored selection from the same commit was extended on 2026-12-21 with all 84 modules of
`GibbsMeasure/Model/` and their import closure (374 files in all), ported to Atlas's Lean and
Mathlib pin with small compatibility edits listed in the porting log. It includes Georgii
Theorem (6.9) at the sharp Peierls threshold in `GibbsMeasure.Model.SharpPhaseTransition`:
for the zero-field, unit-coupling Ising ferromagnet on the square lattice with `Real.log 9 ≤ 2β`,
`MeasureTheory.GibbsMeasure.PeierlsSharp.exists_two_shiftInvariant_gibbs_sharp` gives two
distinct shift-invariant Gibbs measures exchanged by the spin flip. The module builds with the
anchor `CoelestisImports/Admissions/CP_03.lean`; CP-03.1 now maps the exact
phase-coexistence declaration into the catalogue. The admission is intentionally
narrow and does not cover the exact critical temperature or Yang magnetization law.
Human scientific review and Linux sandbox comparator verification remain pending.

### SM-37 · GibbsMeasure pressure

The vendored Apache-2.0 `GibbsMeasure` selection (pin `0be14fa9`, 2026-12-21 extension, file copied unchanged) supplies `GibbsMeasure.Specification.Pressure`. For an absolutely summable, shift-invariant potential on ℤ^d with a probability a priori measure, `Potential.tendsto_logZ_div_card_pressure` (SM-37.1, Georgii Theorem (15.30)(a)) gives |Λ_j|⁻¹ log Z_{Λ_j}(ω_j) → P(Φ) along boxes whose sides all diverge, for arbitrary boundary conditions; `Potential.tendsto_logZ_div_card_pressure_cube` (SM-37.2) is the cube form and `Potential.convexOn_pressure` (SM-37.3, Georgii Proposition (16.1)(a)) gives convexity of the pressure. Atlas admits the module through `CoelestisImports/Admissions/SM_37.lean`. General van Hove sequences, periodic boundary conditions and continuum gases are not covered. Human scientific review and Linux sandbox comparator verification remain pending.

### CP-109 · GibbsMeasure harmonic crystal

The vendored Apache-2.0 `GibbsMeasure` selection (pin `0be14fa9`, 2026-12-21 extension) supplies Georgii's Example (13.43). For the nearest-neighbour harmonic crystal on ℤ^d (homogeneous Gaussian coupling J(0) = β, J(±e_l) = −β/(2d), β > 0, real spins), `Potential.nonempty_G_harmonicCrystalCoupling_iff` (CP-109.1) shows that a Gibbs probability measure exists at zero field iff d ≥ 3; `Potential.not_nonempty_G_harmonicCrystalCoupling` (CP-109.2) excludes Gibbs measures for d ≤ 2 at every constant field; `Potential.not_countable_extremePoints_G_harmonicCrystalCoupling` (CP-109.3) gives uncountably many extreme Gibbs measures for d ≥ 3; and `Potential.isInvariant_spinTranslation_const_harmonicCrystalCoupling` (CP-109.4) records the uniform-shift symmetry of the specification. Atlas admits the modules through `CoelestisImports/Admissions/CP_109.lean`. `GaussianHarmonicCrystalLowDim.lean` and `GaussianHomogeneousExtreme.lean` are copied unchanged; `GaussianHomogeneous.lean` carries the porting edit listed in PORTING.md. Georgii's Theorem (13.36) and Corollary (13.41) for general couplings are present but not mapped. Human scientific review and Linux sandbox comparator verification remain pending.

### CP-17 · PaperLib

The Apache-2.0 [PaperLib selection](../vendor/PaperLib/PORTING.md) supplies two proofs for independent nearest-neighbor bond percolation on the infinite square lattice. CP-17.1 gives the upper bound `p_c ≤ 1/2` at every vertex. CP-17.2 bounds the probability that any fixed vertex belongs to an infinite open cluster by `θ(p,x) ≥ 2p−1` for `p ≥ 1/2`. PaperLib derives the estimate from planar crossing duality and Duminil-Copin–Tassion sharpness. The [TauCeti dependencies](../vendor/TauCeti/PORTING.md) construct and analyze infinite independent products. The selected files and dependencies compile unchanged on Atlas's Lean/Mathlib pin. Harris's nonpercolation at `p = 1/2` and the exact equality remain open in Atlas. Human scientific review is pending.

CD-12.1–CD-12.2 select the pointwise Berry matrix-element and clean massive-Dirac
Hall-density identities from the pinned, already vendored LeanCondensedMatter tree.
The Brillouin-zone integral and TKNN conductance quantization remain open.

### FL-14 · Periodic Leray–Hopf global weak existence

[leray-hopf v0.2.1](https://github.com/uda-lab/leray-hopf/releases/tag/v0.2.1), commit `e704400f2fb2f26b2ee7f4372c3e1ecbbc82f3dc`, Apache-2.0, upstream Lean `v4.31.0-rc2`. The admitted theorem on the periodic 3-torus assumes positive viscosity and an arbitrary divergence-free L² initial datum. One curve satisfies the homogeneous separated-variable weak formulation, the energy inequality, initial trace and energy-class conditions at all finite positive horizons. The whole-space capstone `exists_global_lerayHopf_r3` and its 51 further source files from the same commit were vendored on 2026-12-17 with owner approval and build since 2026-12-18 after porting edits (standard axioms only); they are not yet a catalogue proposition. Human scientific review pending. See the [port record](../vendor/leray-hopf/PORTING.md).

### AC-12 · Borde–Guth–Vilenkin bounds and past incompleteness

AC-12.1 and AC-12.2 select the null and noncomoving timelike averaged bounds
from the unchanged `BGV.General` module. In a real normed-space coordinate
model with curves defined on ℝ, the theorems rule out a uniform positive lower
bound on average expansion over past intervals ending at one fixed time and
starting arbitrarily early. The coordinate geodesic equation, the observer
covector derivative, interval integrability and γ > 0 or γ > 1 are explicit
hypotheses. AC-43 additionally records four finite-interval coordinate-model bounds and integral identities from the same module. See the AC-43 catalogue entry for the proposition-level mapping.

The local [AC-12.3 proof](../Coelestis/Astrophysics/BGVManifoldParent.lean)
uses the canonical Levi–Civita connection on a time-oriented Lorentzian manifold.
It bounds the past end of the maximal affine parameter domain of a future null
or noncomoving unit timelike geodesic under a uniform positive lower bound on
averaged directional expansion. The AC-12 parent passed the Linux sandbox
comparator and retains the original coordinate-model sources.

Both declarations build and use only standard axioms with the
Atlas toolchain. Human scientific review is pending. See the
[source and verification record](../vendor/bgv-lean/PORTING.md) and
[Borde, Guth and Vilenkin, Sec. III](https://arxiv.org/abs/gr-qc/0110012).

<a id="pl-16"></a>
### PL-16 · Nonlinear Landau damping · dependency audit

The pinned [independent proof](https://github.com/Jacob24876/LandauDamping-Public/blob/6fc79bc704afe76a1782c4b9bbc52215343449f8/LandauDamping/Book/PublicAssembly/IndependentTheorem.lean#L18)
uses [AnalysisBase](https://github.com/Jacob24876/AnalysisBase-Public/tree/a9f03762a62267ddfeddc2e5151c27ec637bf820).
Both are Apache-2.0, Lean v4.29.1. Counts below exclude Mathlib. Atlas retains the full 822-module closure, including both re-exports.
See the [747 proof-side files](../vendor/LandauDamping/PORTING.md) and
[75 analysis dependencies](../vendor/AnalysisBase/PORTING.md). Both retain the upstream module layout. The linked porting records list local Lean and Mathlib compatibility changes.
The selected upstream theorem remains indexed as PL-16.1. The
[admission module](../CoelestisImports/Admissions/PL_16.lean) includes this closure in
the default import build. On 2026-12-18 the targeted
`lake build +LandauDamping.Book.PublicAssembly.IndependentTheorem` succeeded in Atlas.
`#print axioms LandauDamping.Limit.thm_MV_public_implies_independent` reported only
`propext`, `Classical.choice` and `Quot.sound`. The conclusion is the upstream
`IndepMV.MVStatement`. Some auxiliary norm identities now explicitly require
a.e. strong measurability because Mathlib changed how `eLpNorm` handles nonmeasurable
functions. The public statement retains its original hypotheses. The theorem
covers small analytic Schwartz backgrounds and small smooth real zero-mass
perturbations with finite Gevrey bounds for `1/3 < s < 1`. It proves existence
for forward time, uniqueness within the prescribed physical competitor class,
a weighted Fourier field bound, and scattering of the profile in the
free-transport frame. Human scientific review remains pending.

The local [PL-16.2 proof](../Coelestis/Plasma/NonlinearLandauDampingLowOrderParent.lean)
proves forward existence, same-data uniqueness, physical electric-field decay and
Gevrey scattering at the printed moment and classical competitor orders. The
competitor class requires classical phase-space slices. The PL-16 parent passed
the Linux sandbox comparator and retains the original upstream proof and pin.

| Entry under LandauDamping.Book | LandauDamping | AnalysisBase | Scope |
|---|---:|---:|---|
| Independent.Statement | 6 | 0 | Definitions and proposition only |
| PublicAssembly.PhysicalDatum | 597 | 69 | Requires additional uniform RegClassResidual bounds |
| PublicAssembly.IndependentTheorem | 747 | 75 | Selected proof under its explicit analytic and Gevrey hypotheses |
| Same proof with two re-exports bypassed | 745 | 75 | Static proposal, unverified |

Starting at the selected module, follow imports recursively across both pins.
The resulting 822 files exclude 129 of the two libraries' 951 namespace modules.
No selected file matched another selected file or an existing vendor file byte for byte.
The positive-source branch alone reaches 814 modules. Removing redundant direct
imports leaves all their transitively reachable files in place.

Two modules contain only imports and comments. To reproduce the 820-file graph,
replace `Gevrey.BootstrapContinuity` in `Gevrey.GlobalClosure.Data` with
its `.Energy` and `.Density` imports. Replace `Limit.RegLicence.Shear` in both
`Limit.RegLicence.Class` and `Limit.RegLicence.Cancel` with `Limit.Existence.FiniteMode`.
Paths here are relative to `LandauDamping`. Static traversal then reaches exactly
the original set minus the two forwarding modules. This alternative is not applied. It would save two files and require
verification of the revised import headers. The six-file statement cannot be counted as a proof.

### MD-26 · crnt-lean finite Markov chains

MD-26.1–MD-26.3 select three declarations from the pinned, already vendored
[crnt-lean](../vendor/crnt-lean/PORTING.md) closure (MIT). The modules
`CRNT.Stochastic.ErgodicConvergenceGeneral`, `CRNT.Stochastic.ErgodicConvergence` and
`CRNT.LinearAlgebra.PerronFrobenius` are existing roots of the `CRNT` Lake library, and the three
files carry no porting edits. The statements use the column-stochastic convention: a nonnegative
matrix with an entrywise positive power carries every vector of total sum one to a positive
stationary probability vector; a Doeblin ℓ¹ contraction holds under an entry floor; and fixed
vectors of a strongly connected nonnegative matrix are multiples of a positive one. The Metropolis
convergence corollary for MD-05 and continuous-time chains are not covered. Human scientific review pending.

### QI-140 · CSDDamping phase estimation

[csd-lean4](https://github.com/zblore/csd-lean4/tree/b958212a9c0a24d51d1e02753477ed8f9d6437e5), Apache-2.0, upstream v4.33.0, the pin already vendored for QA-24. Unchanged files, no porting edits. See the vendored [PORTING.md](../vendor/CSDDamping/PORTING.md).

QI-140.1–QI-140.3 select three declarations from the Mathlib-only modules `CsdLean4.Mathlib.QuantumInfo.Register`, `.Fourier` and `.PhaseEstimation`, now roots of the `CSDDamping` Lake library. On a T-level counting register the inverse quantum Fourier transform sends the phase state of an exact phase j₀/T to |j₀⟩, so j₀ is read out with probability 1; for an arbitrary real phase the nearest counting index is read out with probability at least 4/π². The readout theorem takes the exact Fourier column as its input, for every T ≥ 1. Atlas QI-141 supplies scalar eigenvector kickback and the identification with the separately defined real-phase state when T = 2^t. The joint controlled-U circuit, non-dyadic kickback, and success amplification are outside these results. Human scientific review pending.

### CG-20 · CslibForest

[cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/183716a81d5c7cb46ad6b44df3e562bb7f09d8f8), Apache-2.0, upstream v4.37.0 with Mathlib b19a33db. Four compatibility edits in a nine-file closure; the leanprover/cslib dependency is dropped. See the vendored [PORTING.md](../vendor/CslibForest/PORTING.md).

CG-20.1 selects `Cslib.InterlacingFamilies.matchingPoly_eq_charpoly_of_isAcyclic`: for a finite forest, the matching polynomial summed over sets of vertex-disjoint edges equals the characteristic polynomial of the real adjacency matrix. The result is over ℝ and independent of the local Sachs proof of CG-05. Graphs with cycles are not covered. CG-20.2 selects `Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_isAcyclic` from the same file: for a finite forest with every vertex degree at most d ≥ 2, every real root of the adjacency characteristic polynomial satisfies |λ| < 2√(d − 1) (Heilmann–Lieb). It rewrites with CG-20.1 and applies the file's bound for matching-polynomial roots of an arbitrary finite graph, which is not mapped separately. Human scientific review pending.

### KN-14 · crnt-lean tree-constant foundation

The vendored MIT-licensed `crnt-lean` closure supplies `CRNT.Equilibria.TreeConstants`,
including `Network.treeConstant_kineticKernel`, the directed Matrix–Tree theorem in
kinetic-kernel form, rooted-tree flow balance, and weak-reversibility consequences.
Atlas admits this upstream module through `CoelestisImports/Admissions/KN_14.lean`.
The determinantal or cofactor presentation remains a separate formalization target.
The exact upstream commit and porting edits are recorded in
[`vendor/crnt-lean/PORTING.md`](../vendor/crnt-lean/PORTING.md).

### KN-14 · terminal kinetic-kernel dimension

The vendored MIT-licensed `crnt-lean` closure also supplies
`CRNT.Deficiency.TerminalKernelDimension`. Its theorems identify the kinetic-Laplacian
kernel with the span of terminal strong-linkage-class modes and identify its dimension
with the number of terminal strong linkage classes. Atlas admits this foundation through
`CoelestisImports/Admissions/KN_14_TerminalKernelDimension.lean`. The exact source and
porting edits are recorded in `vendor/crnt-lean/PORTING.md`.

The KN-14 admission also exposes `CRNT.Deficiency.TerminalSLCKernel` through
`CoelestisImports/Admissions/KN_14_TerminalSLCKernel.lean`. It supplies a strictly
positive kinetic-kernel mode on each terminal strong linkage class and uniqueness
up to scalar for vectors supported on that class. The determinant/cofactor form of
the Matrix–Tree theorem remains separate.

### CRNT.Theorems.DeficiencyZero.BirchExistence · crnt-lean Birch existence foundation

The vendored MIT-licensed `crnt-lean` closure supplies the analytic core of Birch existence through
`CRNT.Theorems.DeficiencyZero.BirchExistence`. The admitted declarations include the dual objective
lower bound, coercivity, finite-dimensional minimizer, first-order orthogonality, and the existence
statement `CRNT.birch_existence`. The exact upstream commit and porting edits are recorded in
[`vendor/crnt-lean/PORTING.md`](../vendor/crnt-lean/PORTING.md). The admission does not add a new local
proof or extend the theorem beyond its finite-dimensional positive-vector setting. It is shared
infrastructure, not the admission of a catalogue entry; KN-04 and KN-21 rely on it through their
own source modules.

### KN-14 · terminal strong-linkage-class kernel mode

`CRNT.Deficiency.TerminalSLCKernel` supplies a positive kinetic-kernel mode supported
on a terminal strong linkage class. Atlas admits it through
`CoelestisImports/Admissions/KN_14_TerminalSLCKernel.lean` from the vendored MIT
`crnt-lean` closure. The source pin and porting edits are recorded in
`vendor/crnt-lean/PORTING.md`.

### QA-16.1 · Hilbert6 bounded spectral theorem

The vendored Apache-2.0 `hilbert6` source supplies
`Hilbert6.Spectral.SpectralTheorem`, including
`Hilbert6.Spectral.existsUnique_spectralMeasure` for bounded self-adjoint operators.
The admission anchor is
`CoelestisImports/Admissions/QA_16_SpectralTheorem.lean`. Source pinning and porting edits are
recorded in `vendor/hilbert6/PORTING.md`. The unbounded Cayley theorem is admitted
separately.

### QA-16 support · Hilbert6 spectral admissions overview

The Apache-2.0 vendored `hilbert6` closure supplies the bounded self-adjoint spectral theorem through `Hilbert6.Spectral.SpectralTheorem` and the unbounded self-adjoint Cayley-transform theorem through `Hilbert6.Spectral.Unbounded.Cayley`. Atlas exposes these declarations through `CoelestisImports/Admissions/QA_16_SpectralTheorem.lean` and `CoelestisImports/Admissions/QA_16_Cayley.lean`. The source pin and porting edits are recorded in [`vendor/hilbert6/PORTING.md`](../vendor/hilbert6/PORTING.md).

### QA-16.2 · Hilbert6 unbounded Cayley spectral theorem

The vendored Apache-2.0 `hilbert6` source supplies
`Hilbert6.Spectral.Unbounded.Cayley`, including
`Hilbert6.Spectral.Unbounded.existsUnique_spectralMeasure_unbounded` for densely
defined self-adjoint operators. The admission anchor is
`CoelestisImports/Admissions/QA_16_Cayley.lean`.

### GibbsMeasure.Specification.Existence · GibbsMeasure existence foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies `GibbsMeasure.Specification.Existence`.
The module includes the local thermodynamic-limit result
`MeasureTheory.GibbsMeasure.exists_isLocalThermodynamicLimit_mem_GP` under its quasilocality
and local equicontinuity hypotheses, together with compact-spin weak existence
`MeasureTheory.GibbsMeasure.existence_of_gibbsMeasure_compact_weak`. Atlas admits this
module through `CoelestisImports/Admissions/GibbsMeasure_Foundations.lean`. These results provide existence
of Gibbs measures in the stated settings and do not formalize a model-specific phase
transition or uniqueness theorem. This anchor and the other GibbsMeasure foundation anchors below are
shared infrastructure, not admissions of a single catalogue entry: every GibbsMeasure-based entry
(SM-37, CP-03, CP-13, CP-109, CP-111) imports them transitively. Source pinning and porting edits are recorded in
`vendor/GibbsMeasure/PORTING.md`.

### GibbsMeasure.Topology.ClusterPoints · GibbsMeasure cluster-point foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Topology.ClusterPoints`. The admitted declarations include
`MeasureTheory.GibbsMeasure.exists_isProjectiveLimit_finVolMeasure`,
`MeasureTheory.GibbsMeasure.exists_tendsto_of_locallyEquicontinuous`, and
`MeasureTheory.GibbsMeasure.exists_mapClusterPt_of_locallyEquicontinuous`.
They formalize cluster-point and local-convergence existence under the stated
standard-Borel and local-equicontinuity hypotheses. The admission anchor is
`CoelestisImports/Admissions/GibbsMeasure_Foundations_ClusterPoints.lean`. This module remains an
independent admission because its Kolmogorov extension namespace conflicts with
the Mathlib declaration already used by the aggregate import root. Source pinning
and porting edits are recorded in `vendor/GibbsMeasure/PORTING.md`.

### QA-16 support · Hilbert6 bounded Borel functional calculus

The vendored Apache-2.0 `hilbert6` closure supplies `Hilbert6.Spectral.BorelCalculus`.
It includes the bounded quadratic-form construction, the unique operator-valued Borel
calculus, linearity, multiplicativity and the Borel-generating class results for bounded
self-adjoint operators. The admission anchor is
`CoelestisImports/Admissions/QA_16_BorelCalculus.lean`. Source pinning and porting
edits are recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 bounded spectral prerequisites

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Basic`. It provides the reusable bounded-operator,
resolvent, adjoint, projection norm, simple-function approximation, and bounded
convergence infrastructure used by the later spectral modules. The admission
anchor is `CoelestisImports/Admissions/QA_16_SpectralBasic.lean`. Source pinning
and porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 projection-valued measure foundation

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.ProjectionValuedMeasure`. The module defines projection-valued
measures on measurable spaces and proves the associated scalar measure,
orthogonality over disjoint measurable sets, finite-partition norm identities,
and convergence of mutually orthogonal projection sums. Atlas exposes this
module through `CoelestisImports/Admissions/QA_16_ProjectionValuedMeasure.lean`.
The source pin and porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 operator-valued integral

The vendored Apache-2.0 `hilbert6` closure supplies `Hilbert6.Spectral.OperatorIntegral`.
It defines the bounded measurable operator-valued integral against a projection-valued measure,
with linearity, indicator evaluation, norm bounds, multiplicativity, and conjugation/adjoint
compatibility. The admission anchor is
`CoelestisImports/Admissions/QA_16_OperatorIntegral.lean`. Source pinning and porting edits
are recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 continuous functional calculus

The vendored Apache-2.0 `hilbert6` closure supplies `Hilbert6.Spectral.ContinuousCalculus`.
It provides the continuous functional calculus for bounded self-adjoint operators and its
compatibility with the spectral representation. The admission anchor is
`CoelestisImports/Admissions/QA_16_ContinuousCalculus.lean`. Source pinning and porting edits
are recorded in `vendor/hilbert6/PORTING.md`.

### FL-22 · PDEAtlas Euclidean derivative calculus foundation

The vendored Apache-2.0 PDEAtlas closure supplies `PDE.FDeriv.Calculus`, including coordinate derivative and Laplacian rules, advective derivative identities, and first- and second-order chain rules under the explicit regularity hypotheses in the upstream module. Atlas admits this module through `CoelestisImports/Admissions/FL_22_FDerivCalculus.lean`. The selected declarations provide reusable calculus infrastructure for fluid and continuum-mechanics formalizations. Source pinning and compatibility edits are recorded in `vendor/BettiPDE/PORTING.md`.

### GibbsMeasure.Mathlib.Probability.Martingale.Convergence · GibbsMeasure reversed-martingale convergence foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.Probability.Martingale.Convergence`. The admission exposes the
reversed-martingale conditional-expectation results, including almost-everywhere
convergence under an antitone filtration and the corresponding integrability and
Lp convergence statements. It is kept as an independent admission because the
GibbsMeasure Kolmogorov extension namespace conflicts with the Mathlib declaration
used by the aggregate import root. The source pin and porting edits are recorded in
`vendor/GibbsMeasure/PORTING.md`.

### QA-16 support · Hilbert6 unbounded functional calculus

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.FunctionalCalculus`. It defines the spectral measure
of a self-adjoint unbounded operator and the associated measurable functional
calculus, including the identity integral and uniqueness of the spectral measure
under the stated domain hypotheses. The admission anchor is
`CoelestisImports/Admissions/QA_16_UnboundedFunctionalCalculus.lean`. Source pinning
and porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### GibbsMeasure.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic · GibbsMeasure conditional-expectation foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`.
The module extends Mathlib's conditional expectation with finite-measure set-integral
identities, integrability transfer and almost-everywhere identification lemmas for
indicator functions. Atlas admits it through
`CoelestisImports/Admissions/GibbsMeasure_Foundations_ConditionalExpectation.lean`. It remains an
independent admission because the GibbsMeasure Kolmogorov extension namespace conflicts
with the Mathlib declaration used by the aggregate import root. Source pinning and
porting edits are recorded in `vendor/GibbsMeasure/PORTING.md`.


### MarkovProcess · continuous-path Markov-process foundation

The vendored Apache-2.0 `MarkovProcess` admission exposes the selected 100-module transitive
closure of `MarkovProcess.Main`. It supplies reusable APIs for Feller semigroups, continuous-path
processes, finite-dimensional marginals, Kolmogorov regularity, stopping-time restart and strong
Markov constructions. The admission anchor is
`CoelestisImports/Admissions/MarkovProcess.lean`. The upstream pin, license, exclusions and the
five Atlas Mathlib compatibility edits are recorded in `vendor/MarkovProcess/PORTING.md`; the
source registry is `census/libraries.toml`. No Atlas catalogue proposition is claimed by this
admission yet.

### BrownianMotion · Brownian motion and Kolmogorov–Chentsov foundation

The vendored Apache-2.0 `BrownianMotion` library is the sorry-free 69-module selection of
[RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion) at commit
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, admitted as a shared foundation. It constructs a real
Brownian motion with continuous, locally Hölder paths (`ProbabilityTheory.brownian`,
`ProbabilityTheory.isBrownianReal_brownian`) from the Gaussian projective limit and the
Kolmogorov–Chentsov theorem (`ProbabilityTheory.exists_modification_holder`), and supplies
Gaussian-process, Choquet-capacity, debut and measurable-section, càdlàg, predictable-process and
simple-process stochastic-integral groundwork. The predicates `IsPreBrownianReal` and
`IsBrownianReal` are Mathlib's. Upstream modules containing `sorry` (Doob L^p, Doob–Meyer, Komlós,
local martingales, optional sampling, uniform integrability, square-integrable martingales,
quadratic variation, law of the iterated logarithm) and their dependents are not vendored. The Lake
library `BrownianMotion` is not a default target. Selection, exclusions and the six API-compatibility
edits are recorded in `vendor/BrownianMotion/PORTING.md`. No Atlas catalogue proposition is claimed
by this admission yet.

### StochasticCalculus · Itô calculus, Girsanov and Black–Scholes foundation

The vendored Apache-2.0 `StochasticCalculus` library is the full 66-module library of
[savarin/lean-stochastic-calculus](https://github.com/savarin/lean-stochastic-calculus) at commit
`bde839683ba3cf1bf149355a40e9de9522babe92`, admitted as a shared foundation. It constructs the Itô
integral of predictable square-integrable integrands against Brownian motion
(`StochasticCalculus.naturalItoIntegral`, isometry `StochasticCalculus.norm_naturalItoIntegral`),
proves the quadratic variation of Brownian motion
(`StochasticCalculus.quadraticVariation_brownian_interval`), a general time-dependent Itô formula
for Itô processes (`StochasticCalculus.exists_ito_formula_of_characteristics`), the Doléans-Dade
exponential, Novikov's condition, the predictable Girsanov theorem
(`StochasticCalculus.GirsanovDensityData.isPreBrownianReal_girsanovShiftedBrownian_predictable`),
geometric Brownian motion as a strong solution of the linear SDE, and the Black–Scholes call price
under the risk-neutral measure (`StochasticCalculus.BlackScholes.black_scholes`). It uses Mathlib's
`IsBrownianReal`, the same definition as `vendor/BrownianMotion`. The Palomar challenge and solution
files are not vendored. The Lake library `StochasticCalculus` is not a default target. API-compatibility
edits in 19 files are recorded in `vendor/StochasticCalculus/PORTING.md`. No Atlas catalogue
proposition is claimed by this admission yet.

### First duplicate-source comparison · read-only reconciliation

The first source comparison is declaration-level. A shared theory title is not
enough to remove a source, so the entries below retain provenance until their
hypotheses and conclusions have been compared line by line.

| Entry | Sources currently indexed | Initial maintenance decision |
|---|---|---|
| `NE-08` | Ripple CTMC; CrooksJarzynskiLean | Keep Ripple for the finite-generator Kolmogorov propositions. Keep CrooksJarzynskiLean for path-law, concatenation and reversal propositions. No duplicate theorem has been established. |
| `QD-01` | lean_dft; fqchem | Keep the first three bounded-family propagator results from lean_dft. Keep the FQChem unitary-evolution result as a distinct differentiable-group formulation until the domains are matched. |
| `DF-02` | FormalChem; lean_dft | Keep the finite constrained-search result from FormalChem and the lattice Hohenberg–Kohn results from lean_dft. The counterexamples remain separate propositions. |
| `SM-01` | FormalChem, lean_dft | FormalChem supplies the classical ensemble (.1–.2), the finite Gibbs inequality and equality criterion (.13–.14), and the entropy and Helmholtz identities (.15–.16). The finite quantum Gibbs results (.3–.12) come from lean_dft. |
| `SM-02` | lean_dft; LeanCondensedMatter; RegisterGravity | Keep the quantum finite-dimensional variational results and the Shannon maximum-entropy result separate. The RegisterGravity entry is not a replacement for the operator formulation. |
| `SM-03` | FormalChem, lean_dft | FormalChem supplies the static identities (.1–.5), including the slope of log Z and the sign and zero criterion for heat capacity. See RS-05 and RS-07 for the dynamical spectral results from lean_dft. |
| `SM-10` | LeanCondensedMatter; lean_dft | Keep the spectral and trace formulations as separate propositions. They share a theorem family but not an identical contract. |
| `SS-02` | wallpaper-groups; crystallographic-restriction; LeanCondensedMatter | Keep the planar classification, general integral-matrix restriction, and atomic-configuration corollary distinct. |
| `EA-17` | lean-mechanics; LeanSolid | Keep the smooth compact-support and Sobolev-domain inequalities as separate scope levels. |
| `EA-18` | lean-mechanics; LeanSolid | Keep the stationarity equivalence and the clamped weak-solution existence theorem separate. |

This comparison does not delete vendor files, change catalogue status, or
promote a canonical source. The next step is to record declaration-level
equivalence only where the hypotheses and conclusions are genuinely identical.

### QA-16 support · Hilbert6 Borel-class bootstrap

The vendored Apache-2.0 `hilbert6` closure supplies `Hilbert6.Spectral.BorelClasses`.
It formalizes the monotone-class and Borel-generation infrastructure that extends
continuous functional calculus to bounded Borel functions. Atlas admits this module
through `CoelestisImports/Admissions/QA_16_BorelClasses.lean`. Source pinning and
porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 unbounded spectrum foundation

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.Spectrum`. It defines the resolvent and spectrum of a
densely defined partially defined operator, relates the construction to bounded
operators, and proves that the spectrum of a self-adjoint unbounded operator is real.
Atlas admits this module through
`CoelestisImports/Admissions/QA_16_UnboundedSpectrum.lean`. Source pinning and
porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### GibbsMeasure.Mathlib.Probability.TailTriviality · GibbsMeasure tail-triviality foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.Probability.TailTriviality`. The module formalizes the conditional-expectation
form of tail triviality and the Georgii zero-one law, including
`MeasureTheory.forall_measure_eq_zero_or_one_iInf_iff` and the directed-index variant.
Atlas admits this module through `CoelestisImports/Admissions/GibbsMeasure_Foundations_TailTriviality.lean`.
It remains an independent admission because the GibbsMeasure Kolmogorov extension namespace
conflicts with the Mathlib declaration used by the aggregate import root. Source pinning and
porting edits are recorded in `vendor/GibbsMeasure/PORTING.md`.

### FL-22 · PDEAtlas compact-support integration by parts

The vendored Apache-2.0 PDEAtlas closure supplies
`PDE.Analysis.Calculus.IntegrationByParts.CompactSupport`. Its central declaration
`PDE.integral_fderiv_eq_zero_of_hasCompactSupport` states that every directional
derivative of a compactly supported continuously differentiable scalar function on
a finite-dimensional real normed space has zero integral with respect to an additive
Haar measure. Atlas admits this reusable weak-form identity through
`CoelestisImports/Admissions/FL_22_IntegrationByPartsCompactSupport.lean`.
The source pin and compatibility edits are recorded in `vendor/BettiPDE/PORTING.md`.

### FL-22 · PDEAtlas dominated convergence in Lᵖ

The vendored Apache-2.0 PDEAtlas closure supplies `PDE.Analysis.MeasureTheory.DominatedLp`.
It provides domination-preserving uniform integrability and uniform tightness, together
with an almost-everywhere dominated convergence theorem for `Lᵖ` norms under the explicit
measurability and exponent hypotheses. Atlas admits this module through
`CoelestisImports/Admissions/FL_22_DominatedLp.lean`. Source pinning and compatibility
edits are recorded in `vendor/BettiPDE/PORTING.md`.

### FL-22 · PDEAtlas rank-one determinant foundation

The vendored Apache-2.0 PDEAtlas closure supplies
`PDE.Analysis.LinearAlgebra.Determinant.RankOne`. It proves the determinant of
`id + ℓ.smulRight v` is `1 + ℓ v`, together with the determinant-one shear
corollary when `ℓ v = 0`. Atlas admits this module through
`CoelestisImports/Admissions/FL_22_RankOneDeterminant.lean`. Source pinning and
compatibility edits are recorded in `vendor/BettiPDE/PORTING.md`.

### GibbsMeasure.Mathlib.Probability.Kernel.Proper · GibbsMeasure proper-kernel foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.Probability.Kernel.Proper`. The module records reusable
integration consequences of proper probability kernels, including pulling out
bounded measurable factors and almost-everywhere constancy under a proper kernel.
Atlas admits it through `CoelestisImports/Admissions/GibbsMeasure_Foundations_ProperKernel.lean`.
It remains an independent admission because the GibbsMeasure probability closure
conflicts with declarations already used by the aggregate import root. Source
pinning and porting edits are recorded in `vendor/GibbsMeasure/PORTING.md`.

### QA-16 support · Hilbert6 unbounded spectral eigenvectors

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.Eigenvector`. It proves spectral-measure moments and variance
identities for vectors in the operator domain, and identifies spectral projections and bounded
functional-calculus actions on eigenvectors. Atlas admits this reusable module through
`CoelestisImports/Admissions/QA_16_UnboundedEigenvector.lean`. Source pinning and porting edits
are recorded in `vendor/hilbert6/PORTING.md`.

### GibbsMeasure.Mathlib.Probability.Kernel.Composition.MeasureComp · GibbsMeasure kernel-composition foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.Probability.Kernel.Composition.MeasureComp`. The module proves
integral composition and bind identities for integrable functions under composed
probability kernels. Atlas admits it through
`CoelestisImports/Admissions/GibbsMeasure_Foundations_MeasureKernelComposition.lean`. It remains an
independent admission because the GibbsMeasure probability closure conflicts with
the aggregate Mathlib import root. Source pinning and porting edits are recorded in
`vendor/GibbsMeasure/PORTING.md`.

### QA-16 support · Hilbert6 unbounded-operator basics

The vendored Apache-2.0 `hilbert6` closure supplies `Hilbert6.Spectral.Unbounded.Basic`.
It defines dense-domain operators, adjoints, symmetric operators and positive operators,
with the associated domain and inner-product lemmas. Atlas admits this reusable foundation
through `CoelestisImports/Admissions/QA_16_UnboundedBasic.lean`. Source pinning and porting
edits are recorded in `vendor/hilbert6/PORTING.md`.

### GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.TrivialOn · GibbsMeasure measurable zero-one-law foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.TrivialOn`. The module proves
measurability for an infimum of sigma-algebras and the almost-everywhere constancy
of measurable maps under a probability zero-one law. Atlas admits it through
`CoelestisImports/Admissions/GibbsMeasure_Foundations_TrivialOn.lean`. It remains an independent
admission because the GibbsMeasure probability closure conflicts with declarations
used by the aggregate import root. Source pinning and porting edits are recorded in
`vendor/GibbsMeasure/PORTING.md`.

### FL-22 · PDEAtlas Lipschitz chain-rule foundation

The vendored Apache-2.0 PDEAtlas closure supplies `PDE.Analysis.Calculus.LipschitzChainRule`.
It provides almost-everywhere derivative and chain-rule statements for a Lipschitz outer map
and a measurable inner function that is differentiable almost everywhere. Atlas admits this
module through `CoelestisImports/Admissions/FL_22_LipschitzChainRule.lean`. Source pinning and
compatibility edits are recorded in `vendor/BettiPDE/PORTING.md`.
### QA-16 support · Hilbert6 unbounded direct sums

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.DirectSum`. It formalizes Hilbert-space direct sums,
internal orthogonal decompositions and componentwise self-adjoint operators on
their maximal domains. Atlas admits this module through
`CoelestisImports/Admissions/QA_16_UnboundedDirectSum.lean`. Source pinning and
porting edits are recorded in `vendor/hilbert6/PORTING.md`.


### FL-22 · PDEAtlas graph-shear foundation

The vendored Apache-2.0 PDEAtlas closure supplies `PDE.Analysis.Calculus.Graph.Shear`.
It defines the graph shear homeomorphism, proves product-measure preservation and the
epigraph integral change of variables, and gives the first-derivative pullback formula
for a C¹ graph shear. Atlas admits the module through
`CoelestisImports/Admissions/FL_22_GraphShear.lean`. Source pinning and compatibility
edits are recorded in `vendor/BettiPDE/PORTING.md`.

### FL-22 · LeanSolid vector-valued L² foundation

The vendored Apache-2.0 LeanSolid source supplies `LeanSolid.Math.VectorL2`.
It decomposes vector-valued `L²` fields into finitely many scalar coordinates and
assembles scalar coordinate fields back into a vector-valued field, with the
corresponding almost-everywhere identities. Atlas builds this reusable module
as a root of the `LeanSolid` library in `lakefile.toml`; no admission file imports it. Source and dependency
pins are recorded in `vendor/LeanSolid/PORTING.md`.

### FL-22 · PDEAtlas smooth truncation foundation

The vendored Apache-2.0 PDEAtlas source supplies `PDE.Analysis.Calculus.SmoothTruncation`.
It provides smooth bounded truncations with derivative control for variational and continuum
models. Atlas builds this reusable module through the `PDE.+` glob of the `BettiPDE`
library in `lakefile.toml`; no admission file imports it. Source and compatibility edits are
recorded in `vendor/BettiPDE/PORTING.md`.

### QA-16 support · Hilbert6 abstract functional calculus

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.AbstractCalculus`. It constructs a projection-valued measure from
an abstract continuous functional calculus and recovers the bounded normal spectral theorem.
Atlas admits this reusable module through
`CoelestisImports/Admissions/QA_16_AbstractCalculus.lean`. Source pinning and porting edits are
recorded in `vendor/hilbert6/PORTING.md`.

### QA-16 support · Hilbert6 commuting unbounded operators

The vendored Apache-2.0 `hilbert6` closure supplies
`Hilbert6.Spectral.Unbounded.Commuting`. It defines unitary commutation for densely defined
operators and proves the associated conjugation and bounded-approximant lemmas. Atlas admits
this reusable module through `CoelestisImports/Admissions/QA_16_Commuting.lean`. Source pinning
and porting edits are recorded in `vendor/hilbert6/PORTING.md`.

### GibbsMeasure.Prereqs.Kernel.Feller · GibbsMeasure Feller-kernel foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies `GibbsMeasure.Prereqs.Kernel.Feller`.
It defines the `ProbabilityTheory.Kernel.IsFeller` interface and the induced bounded-continuous
kernel action and contraction operator for Markov kernels. Atlas admits this reusable topology and
probability-kernel infrastructure through `CoelestisImports/Admissions/GibbsMeasure_Foundations_FellerKernel.lean`.
It remains independent from the aggregate import root because the GibbsMeasure probability closure
has namespace conflicts there. Source pinning and porting edits are recorded in
`vendor/GibbsMeasure/PORTING.md`.

### GibbsMeasure.Mathlib.Topology.Order.LiminfLimsup · GibbsMeasure ultrafilter liminf/limsup foundation

The vendored Apache-2.0 `GibbsMeasure` closure supplies
`GibbsMeasure.Mathlib.Topology.Order.LiminfLimsup`. Its compact-order lemmas compare an ultrafilter
limit with `limsup` and `liminf` along a coarser filter. Atlas admits this reusable topology module
through `CoelestisImports/Admissions/GibbsMeasure_Foundations_UltrafilterLiminfLimsup.lean`. It remains independent
from the aggregate import root because the GibbsMeasure probability closure has namespace conflicts
there. Source pinning and porting edits are recorded in `vendor/GibbsMeasure/PORTING.md`.

### GR-14, GR-27 · pseudo-riemannian singularity-theorem selection (not admitted)

The vendored Apache-2.0 `pseudo-riemannian` closure (or4nge19, commit `751b4067`, 278 files,
library `PseudoRiemannian`) supplies the Hawking and Penrose singularity theorems
(`PseudoRiemannian.TimeOrientation.hawking`, `penrose`), the Raychaudhuri identity for geodesic
vector fields, null focusing and the area transport of a Lie-transported null cut. It builds at the
Atlas pin with only the standard axioms. No catalogue entry imports it yet: GR-14 and GR-27 are
owned by GPT-6.2 Sol medium, which decides the admissions. Source pinning and
porting edits are recorded in `vendor/pseudo-riemannian/PORTING.md`.

### CM-25, PL-06, FL-07 · TauCeti differential-forms selection

`vendor/TauCeti` also holds a 520-file closure from TauCeti commit `e0e414ce` (Mathlib v4.37.0-rc1)
for manifold Stokes, the de Rham complex, the Poincaré lemma, Lie derivatives and Lie transport of
forms, and the Darboux theorem. It builds at the Atlas pin with only the standard axioms after 25
porting edits. CM-25 admits the two Darboux declarations mapped in the catalogue. PL-06 and FL-07
remain unadmitted and are owned by GPT-6.2 Sol medium. The three CP-17 Probability files keep their
earlier pin and still build. Per-file pins and edits are recorded in `vendor/TauCeti/PORTING.md`.

The EL-29 ray-flow extension and the Dobrushin uniqueness proof import TauCeti and GibbsMeasure
together. The TauCeti port adds the suffix `_tauCeti` to three hyperbolic-function lemmas to
distinguish them from the GibbsMeasure declarations. See the [joint import record](../vendor/TauCeti/PORTING.md#joint-imports-with-gibbsmeasure-2026-12-26).

### Admission documentation reconciliation · 2026-12-21

The following admission anchors were compiled directly with the Atlas toolchain
`leanprover/lean4:v4.37.0-rc2` during the 2026-12-21 maintenance pass. The entries expose
upstream declarations only and do not claim a new local proof. Human scientific review and
Linux sandbox comparator verification remain pending for all of them.

- **GibbsMeasure.Model.SharpCriticalTemperature · GibbsMeasure sharp critical-temperature foundation.**
  `CoelestisImports/Admissions/GibbsMeasure_SharpCriticalTemperature.lean` exposes `GibbsMeasure.Model.SharpCriticalTemperature`.
  The selected scope is the definition of the two-dimensional Ising critical inverse temperature
  as an infimum together with the proved bracket in the upstream file. It does not identify the
  numerical value or assert the Onsager/Yang solution. No catalogue entry admits it yet. Source, Apache-2.0 licence and porting
  edits are recorded in `vendor/GibbsMeasure/PORTING.md`.
- **GibbsMeasure.Mathlib.Probability.Martingale.Convergence · GibbsMeasure reversed-martingale convergence foundation.**
  `CoelestisImports/Admissions/GibbsMeasure_Foundations_MartingaleConvergence.lean` exposes
  `GibbsMeasure.Mathlib.Probability.Martingale.Convergence`. This is shared conditional-
  expectation infrastructure and is kept independent of the aggregate GibbsMeasure root because
  of namespace conflicts. The selected closure and Apache-2.0 source record are in
  `vendor/GibbsMeasure/PORTING.md`.
- **CRNT.Theorems.DeficiencyZero.BirchExistence · crnt-lean Birch existence foundation.**
  `CoelestisImports/Admissions/CRNT_BirchExistence.lean` exposes
  `CRNT.Theorems.DeficiencyZero.BirchExistence`. It is an upstream analytic existence result,
  admitted as reusable CRNT infrastructure. The MIT source and porting record are in
  `vendor/crnt-lean/PORTING.md`.
- **NE-05 · Brownian-motion Gaussian construction.**
  `CoelestisImports/Admissions/NE_05.lean` exposes `BrownianMotion.Gaussian.BrownianMotion`.
  The selected scope includes the Gaussian projective-limit construction, covariance,
  continuous modification, martingale property and time-inversion results described by the
  NE-05 catalogue entry. The Apache-2.0 source pin and compatibility edits are recorded in
  `vendor/BrownianMotion/PORTING.md`.
- **NE-57 · Brownian quadratic variation.**
  `CoelestisImports/Admissions/NE_57.lean` exposes `StochasticCalculus.QuadraticVariation`.
  It supplies the uniform-partition L² and in-probability convergence results for Brownian
  quadratic variation. The Apache-2.0 source pin and edits are in
  `vendor/StochasticCalculus/PORTING.md`.
- **NE-58 · natural-filtration Itô integral.**
  `CoelestisImports/Admissions/NE_58.lean` exposes `StochasticCalculus.ItoConstruction`,
  including the norm and inner-product isometries and zero-mean result for the natural-filtration
  integral. The source record is in `vendor/StochasticCalculus/PORTING.md`.
- **NE-59 · characteristic-form Itô formula.**
  `CoelestisImports/Admissions/NE_59.lean` exposes
  `StochasticCalculus.WeightedBracketRiemann`. The selected declaration gives the
  in-probability left-sum formulation under its explicit characteristic hypotheses. The source
  record is in `vendor/StochasticCalculus/PORTING.md`.
- **NE-61 · Doléans–Dade exponential.**
  `CoelestisImports/Admissions/NE_61.lean` exposes `StochasticCalculus.DoleansDade`, including
  the deterministic-bracket Gaussian martingale result. The source record is in
  `vendor/StochasticCalculus/PORTING.md`.
- **NE-62 · Novikov criterion.**
  `CoelestisImports/Admissions/NE_62.lean` exposes `StochasticCalculus.Novikov`, with the
  stopped stochastic exponential martingale result under the upstream packaged hypotheses.
  The source record is in `vendor/StochasticCalculus/PORTING.md`.
- **NE-63 · Girsanov theorem.**
  `CoelestisImports/Admissions/NE_63.lean` exposes `StochasticCalculus.GirsanovTheorem` and
  `GirsanovConstantDrift`, covering the predictable and constant-drift scalar cases at finite
  horizon. The source record is in `vendor/StochasticCalculus/PORTING.md`.
- **NE-64 · geometric Brownian motion.**
  `CoelestisImports/Admissions/NE_64.lean` exposes
  `StochasticCalculus.GeometricBrownianMotion`, including the explicit strong solution of the
  scalar linear SDE in the upstream left-sum sense. The source record is in
  `vendor/StochasticCalculus/PORTING.md`.
- **CM-25 · TauCeti Darboux theorem.**
  `CoelestisImports/Admissions/CM_25.lean` exposes the two Darboux declarations already mapped
  as CM-25.1 and CM-25.2. The Apache-2.0 TauCeti pin and all compatibility edits are recorded in
  `vendor/TauCeti/PORTING.md`; this entry remains `imported-improved` with human and Linux gates
  pending.
- **QI-142 · AxQMLib Fannes continuity inequality.**
  `CoelestisImports/Admissions/QI_142.lean` exposes `AxQM.NC.Ch11.Theorem11_6`. The two weak
  finite-dimensional Fannes bounds are mapped as QI-142.1 and QI-142.2. The source pin, MIT
  licence and porting edits are recorded in `vendor/AxQMLib/PORTING.md`.
- **QM-31 · AxQMLib Mirsky trace-norm inequality.**
  `CoelestisImports/Admissions/QM_31.lean` exposes
  `ToMathlib.Analysis.InnerProductSpace.MirskyInequality`. The selected declaration bounds the
  sum of ordered self-adjoint eigenvalue differences by the trace norm. The source pin and
  porting record are in `vendor/AxQMLib/PORTING.md`.
- **SS-48 · wallpaper-groups Bieberbach plane theorem.**
  `CoelestisImports/Admissions/SS_48.lean` exposes `WallpaperGroups.Geometry.TranslationLatticeRecovery`
  and its `GeometricToStrong` dependencies. The selected scope is the two-dimensional point-group,
  finite-index translation subgroup and full-rank translation-lattice results. The catalogue
  records this planar scope as a complete upstream import. The arbitrary-dimensional commutator
  draft is tracked separately while the higher-dimensional theorem remains open in Atlas. The source record is in `vendor/wallpaper-groups/PORTING.md`.

All 17 wrappers in this reconciliation compiled in isolation during the maintenance pass after
materializing the required vendor `.olean` files. This is a local targeted-build result only.
Human scientific review and Linux sandbox comparator verification remain pending.

### CD-22 (pending) · MCMCPerronFrobenius irreducible Perron–Frobenius

[or4nge19/MCMC](https://github.com/or4nge19/MCMC/tree/581afc0b974c78d53eb2ac671cf6d28be2c35c69), Apache-2.0, upstream Lean/Mathlib `v4.34.1`, downloaded with owner approval on 2026-12-24. `vendor/MCMCPerronFrobenius` holds the nine-module closure of `MCMC/PF/LinearAlgebra/Matrix/PerronFrobenius/Irreducible.lean`; two proofs needed API-drift fixes, recorded in the [port record](../vendor/MCMCPerronFrobenius/PORTING.md). It supplies `Matrix.exists_positive_eigenvector_of_irreducible`, `Matrix.eigenvector_is_positive_of_irreducible`, `Matrix.uniqueness_of_positive_eigenvector_gen` and `Matrix.pft_irreducible` for Mathlib's `Matrix.IsIrreducible` (nonnegative, strongly connected), with only the standard axioms. No catalogue entry maps these declarations yet; CD-22 is the intended user. Human scientific review is pending.
