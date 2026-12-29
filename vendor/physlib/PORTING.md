# Physlib (Physlib, PhyslibAlpha, QuantumInfo), vendored and ported to Lean v4.37.0-rc2

## Source

- Upstream: https://github.com/leanprover-community/physlib, branch `master`, commit
  `b320f771607dc3847f104dab4056110f38ae57da` (2026-12-20), Lean and Mathlib v4.37.0. Apache-2.0
  (`LICENSE`). `README.md` is upstream's file at that commit.
- This replaces the earlier copy of tag `v4.36.0` (commit `7d983883`), which lean_dft pins. None of
  the earlier files or porting edits are kept: every retained file was copied unchanged from
  `b320f771` and then edited only as listed below.
- `source-manifest.json` pins every retained file to this commit: it records each file's upstream
  git blob id, and the SHA-256 of the 50 files edited below. `scripts/check_catalog.py` fails if a
  file differs from upstream without an entry here, or if an edited file changes again without
  updating this table and the manifest together.
- Not copied: upstream `docs/`, `scripts/`, the umbrella files `Physlib.lean`,
  `PhyslibAlpha.lean` and `QuantumInfo.lean`, and the build files. The Lake libraries `Physlib`,
  `PhyslibAlpha` and `QuantumInfo` keep their namespace globs over the retained files and are not
  default targets.

## Current selection

The retained tree has 1050 Lean files (494 Physlib, 501 PhyslibAlpha, 55 QuantumInfo).
The only exclusion from the selection below is `Physlib/QuantumMechanics/Operators/Examples.lean`
at upstream blob `de26ec44ca60513d5d35971bbc0a3e851c104497`. It contains only three TODO
prompts, with no downstream imports or catalogue references. No retained proof changed.

## Original selection (2026-12-21)

The retained tree is the import closure, inside master, of these roots (1051 Lean files: 495
`Physlib`, 501 `PhyslibAlpha`, 55 `QuantumInfo`):

1. Every Physlib, PhyslibAlpha and QuantumInfo module imported by a Lean file of this repository
   outside `vendor/physlib/`, or named by a catalogue `physlib:` source (150 modules). Four of them
   no longer exist at master and were mapped to their successors:
   `Physlib.QuantumMechanics.Operators.AngularMomentum.DimThree` to
   `Physlib.QuantumMechanics.Operators.SpaceD.AngularMomentum.DimThree`;
   `PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GaugeBoson.Realization.FieldStrength` to
   `PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GaugeBoson.AdjointFamily.GaugeLaw`;
   `PhyslibAlpha.Relativity.LorentzGroup.Invariants.RankTwo` to
   `Physlib.Relativity.Tensors.ComplexTensor.Metrics.Basic`; and
   `PhyslibAlpha.Relativity.LorentzGroup.Invariants.RankFour` to
   `PhyslibAlpha.Relativity.Tensors.ComplexTensor.Vector.ContractionTensor` (the last two only partly
   contain the old declarations). Closure: 772 files.
2. Foundation groups, each whole: `Physlib/QuantumMechanics/Operators/**` (30 files),
   `Physlib/QuantumMechanics/HilbertSpaces/**` (26), `PhyslibAlpha/Mathematics/Distribution/**` (13),
   `Physlib/Mathematics/Groups/SpecialUnitary/**` (10), `Physlib/Mathematics/Groups/Unitary/**` (1),
   `PhyslibAlpha/CondensedMatter/Bloch/**` (8), `PhyslibAlpha/CondensedMatter/Crystal/**` (29),
   `Physlib/CondensedMatter/Crystal/**` (8), `Physlib/FluidDynamics/**` (17),
   `Physlib/StatisticalMechanics/**` (9) and `PhyslibAlpha/Relativity/General/**` (70). With their
   closure they add 254 files to the 772.
3. `PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/**` (48 files: the unbounded spectral
   theorem and Stone's theorem), `Physlib/Relativity/LorentzAlgebra/**` (3) and
   `Physlib/Relativity/Special/ProperTime.lean`. They add 25 files.

A module is excluded when its import closure contains `sorry`, `admit`, `axiom`, `native_decide` or
`implemented_by` in code (comments and strings are ignored). At master this concerns only
`Physlib/Meta/Informal/SemiFormal.lean` (an `axiom helper` generated for informal statements) and
`Physlib/Particles/SuperSymmetry/SU5/ChargeSpectrum/ZMod.lean` (`native_decide`); neither is in the
closure of any root, so nothing selected was excluded. The words still occur in comments of
`QuantumInfo/ForMathlib/Misc.lean`, `QuantumInfo/ForMathlib/HermitianMat/CFC.lean` and two
JordanOrderUnit docstrings ("JB axiom").

Compared with the earlier copy, 716 paths remain, 335 are new and 35 are gone: 25 no longer exist
at master (`Operators/{AngularMomentum,AngularMomentum/DimThree,Momentum,Multiplication,Position}`,
moved under `Operators/SpaceD/`; `GaugeBoson/LocalGauge/*`, `GaugeBoson/Realization/*`,
`LocalGaugeData/*`, `Relativity/LightConeDeriv` and `LorentzGroup/Invariants/*`), and 10 are
outside the new closure (among them `Physlib/Meta/Informal/SemiFormal.lean`). The 2026-12-15
oscillator compatibility edits are no longer needed: master already contains them, so the retained
`OneDimension` files no longer import `Coelestis.Shared.SchwartzL2`.

## Build

All 1051 modules build with Lean and Mathlib v4.37.0-rc2 (`lake build` of every module through
the slot runner, 10818 jobs, 2026-12-21), with no `sorry` warnings.

## Changes against upstream (50 files)

The causes fall into four groups, each a difference between Mathlib v4.37.0-rc2 and v4.37.0:

- rc2 has no `IsZeroApply`/`IsAddApply`/`IsSMulApply`/`IsNegApply`/`IsSubApply` instances for
  `Finsupp`, so `FunLike.coe_add` and its siblings (and the generic `add_apply`) do not evaluate
  finitely supported functions. Fixed by adding the `Finsupp` lemma (`Finsupp.coe_add`,
  `Finsupp.smul_apply`, `Finsupp.coe_finsetSum`, ...) to the `simp only` set or `rw`.
- The zero function applied to a point, `0 x`, left by `fderiv_fun_const`, is not reduced by
  `_root_.zero_apply` in rc2. Fixed by adding `Pi.zero_apply`.
- rc2 `Finsupp.single_apply` reads `if a = a' then b else 0`; v4.37.0 reads `if a' = a`. Fixed by
  `eq_comm`, `Finset.sum_ite_eq'`, or by flipping an equation (`.symm`) at the use site.
- Renamed or re-signed lemmas: `LinearPMap.inverse_apply_eq` (subtype points in rc2, membership
  proofs in v4.37.0), `pow_le_pow_left` (rc2 `pow_le_pow_left'` for ordered monoids), and `ℝ≥0`
  (a `Subtype` in rc2, a structure in v4.37.0).

No statement was changed and no declaration was added. Each edited file is credited in
[`catalog/ports/fixes.toml`](../../catalog/ports/fixes.toml) to Claude Opus 5.5 medium.

### Physlib (33 files)

| File | Cause | Change |
|---|---|---|
| `Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean` | `0 t` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | `trajectory_velocity`, `trajectory_acceleration`: add `Pi.zero_apply` to the `simp only` sets |
| `Physlib/ClassicalMechanics/WaveEquation/Basic.lean` | rc2 leaves `0 x` (zero function applied) after `fderiv_fun_const`, and `FunLike.coe_smul` does not reduce `(-(c • L)) 1` for a continuous linear map | add `Pi.zero_apply` next to `fderiv_fun_const` in 6 `simp only` sets; `planeWave_time_deriv_time_deriv`: add `_root_.neg_apply, _root_.smul_apply` to a `simp only` set |
| `Physlib/Electromagnetism/Kinematics/EMPotential.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | add `Finsupp.coe_zero`, `Finsupp.coe_smul`, `Finsupp.coe_add` to three `simp only` sets |
| `Physlib/Electromagnetism/Kinematics/FieldStrength.lean` | rc2 has no `Is*Apply` instances for `Finsupp`; `single_apply` orientation | `toFieldStrength_eq_sum_basis`: add `Finsupp.coe_finsetSum, Finsupp.smul_apply, Finset.sum_ite_eq'`; add `Finsupp.coe_sub/neg/add/smul` next to the `FunLike` lemmas in 6 `simp only` sets |
| `Physlib/Electromagnetism/Kinematics/VectorPotential.lean` | `0 t` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | add `Pi.zero_apply` to a `simp only` set |
| `Physlib/Electromagnetism/TemperedDistributional/Basic.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | add `Finsupp.coe_finsetSum, Finsupp.smul_apply` to a `simp only` set |
| `Physlib/Electromagnetism/TemperedDistributional/Dynamics/KineticTerm.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | add `Finsupp.coe_neg` to two `simp only` sets |
| `Physlib/Electromagnetism/TemperedDistributional/FieldStrength.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | add `Finsupp.coe_sub`, `Finsupp.add_apply`, `Finsupp.smul_apply` to three `simp only` sets |
| `Physlib/Electromagnetism/TemperedDistributional/MagneticField.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | add `Finsupp.coe_finsetSum, Finsupp.smul_apply` to a `simp only` set |
| `Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean` | `0 x` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | add `Pi.zero_apply` to a `simp only` set |
| `Physlib/Mathematics/ForMathlib/LinearPMap.lean` | Mathlib rc2 `LinearPMap.inverse_apply_eq` takes the points as subtypes `{y : f.inverse.domain} {x : f.domain}`; v4.37.0 takes `(hy : y ∈ f.inverse.domain) (hx : x ∈ f.domain)` | 4 call sites (`inverse_ker`, `inverse_inverse`, `inverse_compRestricted_eq`): pass the points to rc2 `inverse_apply_eq` as named subtype arguments `(y := ⟨_, hy⟩)` / `(x := ⟨_, hx⟩)` instead of membership proofs |
| `Physlib/Mathematics/Modules/ConjModule.lean` | rc2 `simp` does not evaluate `(r • f) i` for `f : ι →₀ k` through `FunLike.coe_smul` | `starFinsupp.map_smul'`: add `Finsupp.smul_apply` to the `simp only` set |
| `Physlib/Mathematics/VariationalCalculus/HasVarAdjoint.lean` | `0 x` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | add `Pi.zero_apply` to a `simp only` set |
| `Physlib/QuantumMechanics/HilbertSpaces/SpaceD/PolyBddSchwartzSubmodule.lean` | `pow_le_pow_left` for ordered monoids (`ℝ≥0∞`) is `pow_le_pow_left'` in rc2 | 2 call sites `pow_le_pow_left … 2` → `ENNReal.pow_le_pow_left …` (exponent implicit) |
| `Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean` | same (`LinearPMap.inverse_apply_eq`) | 2 call sites in `mem_regularityDomain_iff`: pass the points as named subtype arguments; the second becomes a local `have h_inv` used in the `simp only` |
| `Physlib/Relativity/LorentzAlgebra/Basis.lean` | rc2 has no `IsAddApply`/`IsSMulApply` for `Finsupp`, so `FunLike.evalLinearMap` on `Fin 2 × Fin 3 →₀ ℝ` does not elaborate; the rc2 `single_apply` orientation gives `x = i` and `1 = 0` conditions | `basis_repr_boost`, `basis_repr_rotation`: `FunLike.evalLinearMap ℝ _ (a, i)` → `Finsupp.lapply (R := ℝ) (a, i)`, `FunLike.evalLinearMap_apply` → `Finsupp.lapply_apply`, and add `Finset.sum_ite_eq'` with `one_ne_zero` or `zero_ne_one` to the `simp only` sets |
| `Physlib/Relativity/Tensors/Basic.lean` | rc2 `Finsupp.single_apply` is `if a = a' then …`, v4.37.0 `if a' = a then …`, so the equations are the other way round | `permT_basis_repr_symm_apply`: `rw [@eq_comm _ φ, @eq_comm _ _ b', eq_iff_iff]` → `rw [eq_iff_iff]` (the rc2 goal is already in the rewritten form) |
| `Physlib/Relativity/Tensors/Constructors.lean` | rc2 has no `IsAddApply` instance for `Finsupp` (see `HermitianMat/Proj.lean`) | `fromTripleT_basis_repr`: add `Finsupp.coe_add` to a `simp only` set |
| `Physlib/Relativity/Tensors/Contraction/Basis.lean` | same (`Finsupp` and `FunLike.coe_smul`/`coe_add`) | add `Finsupp.smul_apply` / `Finsupp.coe_add` to two `simp only` sets |
| `Physlib/Relativity/Tensors/Contraction/CrossToEnd.lean` | rc2 has no `IsAddApply`/`IsSMulApply` for `Finsupp`, so `FunLike.coe_sum`/`coe_smul` do not evaluate finsupp sums | add `Finsupp.coe_finsetSum, Finsupp.smul_apply` to a `simp only` set; the rc2 `single_apply` orientation gives `… = φ` conditions, so also add `@eq_comm _ _ φ` before `Equiv.eq_symm_apply` |
| `Physlib/Relativity/Tensors/Product.lean` | in rc2 `FunLike.coe_smul`/`FunLike.coe_add` do not apply to `Finsupp` | `prodT_basis_repr_apply`: add `Finsupp.smul_apply` or `Finsupp.coe_add` to four `simp only` sets |
| `Physlib/Relativity/Tensors/RealTensor/Metrics/Basic.lean` | same | `coMetric_repr_apply_eq_minkowskiMatrix`, `contrMetric_repr_apply_eq_minkowskiMatrix`: add `Finsupp.coe_finsetSum, Finsupp.smul_apply` to the `simp only` sets |
| `Physlib/Relativity/Tensors/RealTensor/Units/Basic.lean` | rc2 has no `Is*Apply` instances for `Finsupp` | `unitTensor_repr_apply`: add `Finsupp.coe_finsetSum` to two `simp only` sets |
| `Physlib/Relativity/Tensors/RealTensor/Vector/Basic.lean` | rc2 `simp` leaves `(if i = j then 1 else 0) = if j = i then 1 else 0` | `spatialCLM_basis_sum_inr`: add `eq_comm` to the final `simp` set |
| `Physlib/Relativity/Tensors/UnitTensor.lean` | rc2 `Finsupp.single_apply` orientation reverses the `ite` conditions | two `ite_eq_right` arguments: `hx (congrFun h 0)` → `hx (congrFun h 0).symm`, `h (congrFun hc 0).symm` → `h (congrFun hc 0)` |
| `Physlib/SpaceAndTime/Space/Derivatives/Basic.lean` | rc2 leaves `0 x` (zero function applied) after `fderiv_fun_const`, so `comp_zero` does not fire | `deriv_commute`: add `Pi.zero_apply` to the `simp only` set |
| `Physlib/SpaceAndTime/Space/Derivatives/Curl.lean` | same | add `Pi.zero_apply` to 3 `simp only` sets |
| `Physlib/SpaceAndTime/Space/Derivatives/Div.lean` | rc2 `_root_.zero_apply` does not reduce `(0 x) v` (zero function, zero CLM) | `div_const`: add `Pi.zero_apply` to the `simp only` set |
| `Physlib/SpaceAndTime/Space/Slice.lean` | rc2 `_root_.zero_apply` does not reduce `(0 r1) r2` for the derivative of a constant | `fderiv_slice_symm_left_apply`, `fderiv_slice_symm_right_apply`: add `Pi.zero_apply` to the `simp only` sets |
| `Physlib/SpaceAndTime/SpaceTime/Derivatives.lean` | `0 x` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`); rc2 `single_apply` orientation reverses the hypothesis `hx` | add `Pi.zero_apply` to 2 `simp only` sets; 2 call sites `eq_symm_apply.mp hx` → `eq_symm_apply.mp hx.symm` |
| `Physlib/SpaceAndTime/SpaceTime/SpaceTimeAlgebra/Basic.lean` | rc2 `add_apply` does not apply to `Finsupp` | `pderiv_comm`: add `Finsupp.add_apply` to the `simp only` set |
| `Physlib/SpaceAndTime/TimeAndSpace/Basic.lean` | `0 x` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | add `Pi.zero_apply` next to `fderiv_fun_const` in 5 `simp only` sets |
| `Physlib/SpaceAndTime/TimeAndSpace/ConstantTimeDist.lean` | `0 x` after `fderiv_fun_const` (see `WaveEquation/Basic.lean`) | add `Pi.zero_apply` to 4 `simp only` sets |

### PhyslibAlpha (11 files)

| File | Cause | Change |
|---|---|---|
| `PhyslibAlpha/CondensedMatter/Crystal/Reciprocal.lean` | rc2 `Finsupp.single_apply` orientation (see `Tensors/Basic.lean`) leaves `(if j = i …) = if i = j …` | `inner_reciprocalBasis`: add `eq_comm` to the final `simp` set |
| `PhyslibAlpha/Mathematics/Distribution/TimeSliceSmooth.lean` | rc2 `iteratedFDeriv_fun_zero` rewrites to the zero function, leaving `0 p = 0` | `contDiff_fourier_slice_joint`: add `Pi.zero_apply` to the `rw` |
| `PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Cayley/Basic.lean` | rc2 `LinearPMap.inverse_apply_eq` signature (see `ForMathlib/LinearPMap.lean`) | 2 call sites: drop the membership-proof arguments; the subtype points are inferred from the equation `hxy` |
| `PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/CayleySpectralData/Basic.lean` | same | 1 call site, same change |
| `PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/SpectralIntegral/SpecTheorem.lean` | same | 3 call sites, same change |
| `PhyslibAlpha/QuantumMechanics/Hydrogen/Degeneracy.lean` | same | `pderiv_eq_zero_of_isHomogeneous_zero`: `FunLike.coe_zero` → `Finsupp.coe_zero`; `fischerWeight_add_single`, `fischer_add_left`: add `Finsupp.coe_add` to two `simp only` sets |
| `PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean` | same | add `Finsupp.coe_neg` (2 sets) and `Finsupp.coe_add, Finsupp.coe_zero` (1 set) |
| `PhyslibAlpha/Relativity/General/Riemann/Basic.lean` | same | add `Finsupp.coe_neg` (3 sets) and `Finsupp.coe_add, Finsupp.coe_zero` (1 set) next to the `FunLike` lemmas in `simp only` sets |
| `PhyslibAlpha/Relativity/General/Riemann/OfConnection.lean` | same | add `Finsupp.coe_neg` (1 set) and `Finsupp.coe_add, Finsupp.coe_zero` (1 set) |
| `PhyslibAlpha/Relativity/Tensors/ComplexTensor/Vector/InvariantCoeff.lean` | rc2 has no `Is*Apply` instances for `Finsupp`; `single_apply` orientation | `coeffEquiv_symm_apply`: `sum_apply` → `Finsupp.finsetSum_apply`, `smul_apply` → `Finsupp.smul_apply`, add `Finset.sum_ite_eq'` |
| `PhyslibAlpha/Relativity/Tensors/Equivariant.lean` | rc2 has no `IsZeroApply`/`IsAddApply`/`IsSMulApply` for `Finsupp` | `basis_repr_smul`: `FunLike.coe_sum` → `Finsupp.coe_finsetSum`, `smul_apply` → `Finsupp.smul_apply` in two `rw`s |

### QuantumInfo (6 files)

| File | Cause | Change |
|---|---|---|
| `QuantumInfo/Channels/MatrixMap.lean` | rc2 `simp` stops at `Φ (single …) j₁ j₂ = ∑ x, ∑ x_1, Φ (…) j₁ x_1 * star (if …)` | `exists_kraus`: close the goal with one `simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]` |
| `QuantumInfo/ClassicalInfo/Prob.lean` | in rc2 `ℝ≥0` is a `Subtype` (fields `val`, `property`), in v4.37.0 a `Nonneg` structure (field `val_nonneg`, `Nonneg.mk.injEq`, `Nonneg.ext_iff`) | `toNNReal_mk`: right-hand side `{ val := x, val_nonneg := hx.1 }` → `⟨x, hx.1⟩`; `eq_iff_nnreal`: drop `Nonneg.mk.injEq` from the `simp only` set; `zero_lt_negLog`: `Nonneg.ext_iff` → `Subtype.ext_iff` (the forms of the previous port) |
| `QuantumInfo/ForMathlib/HermitianMat/LiebConcavity.lean` | rc2 has no `IsZeroApply` for `Finsupp`, so `FunLike.coe_zero` does not evaluate `(0 : n →₀ ℂ) i` | add `Finsupp.coe_zero` to a `simp only` set |
| `QuantumInfo/ForMathlib/HermitianMat/Proj.lean` | rc2 has no `IsAddApply (n →₀ 𝕜)` instance, so the generic `add_apply` does not apply to `Finsupp` | `projector_add_orthogonal`: `rw [← add_apply, …]` → `rw [← Finsupp.add_apply, …]` (the form of the previous port) |
| `QuantumInfo/ForMathlib/Isometry.lean` | rc2 `simp` leaves `star (if e j = i then 1 else 0) = if e j = i then 1 else 0` | `h_conj_transpose` in `Equiv.Perm.permMatrix_mem_unitaryGroup`: append `; split_ifs <;> simp` after the `simp` |
| `QuantumInfo/States/Pure/Qubit.lean` | after `matrix_expand` rc2 leaves an extra goal `(if tj = ti then 1 else 0) = if ti = tj then 1 else 0` (`Matrix.one_apply` orientation) | `controllize`: close it with `· exact if_congr eq_comm rfl rfl` before the existing `exact` |
