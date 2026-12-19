import Mathlib
import LandauDamping.Base.FieldTrace.FieldBound.ModeBounds

/-!
# Termwise differentiation of the field Fourier series -- P00A `M010.e`

The analytic crux of the field bound. The field is a lattice sum of modes,

    E_ε[h](t,x)ⱼ = ∑_{k ∈ ℤ^d} Ê_ε[h](t,k)ⱼ · e_k(x),

and every statement in slice 8's assembly differentiates it term by term. This module supplies the
licence, in the two shapes the assembly needs:

* `field_component_contDiff` -- each scalar component `x ↦ E_ε[h](t,x)ⱼ` is `C^N` for every `N`,
  from Mathlib's `contDiff_tsum` against the Fréchet majorant of `M010.d`;
* `iteratedCoordDerivX_field_eq_tsum` -- the coordinate identity
  `∂_x^β E_ε[h](t,x)ⱼ = ∑'_k Ê_ε[h](t,k)ⱼ • ∂_x^β e_k(x)`, which is what actually gets *estimated*.

## Why two mechanisms and not one

`contDiff_tsum` gives smoothness but says nothing about *which* function the derivative is; the
coordinate identity gives the value but presupposes differentiability at each step. They are used
for different purposes downstream -- the first to know `field` is smooth enough to commute with a
continuous linear map, the second to bound `‖∂_x^β E‖` modewise -- and neither implies the other
cheaply. Hence the module carries both, exactly as the source does, and pays for the two
normalizations of `M010.d` (`fieldFrechetMajorant` with its `√d` per order,
`fieldCoordMajorant` without).

## The summability class, and why it is a class

The coordinate identity is proved one axis at a time, and each step multiplies the coefficient
family `c` by `(i kⱼ)^{βⱼ}`. To iterate, the hypothesis must survive that multiplication, so it
cannot be a single summability statement: it is the *class*

    ∀ m : ℕ, Summable (fun k => ‖c k‖ · |k|^m)          (`coordSummable_mul`)

-- summable against every polynomial weight. Multiplying `c` by anything bounded by `|k|^M` shifts
`m` to `M + m` and stays inside, which is the whole point. The field's own coefficients lie in the
class by `field_coeff_coordSummable`, which is `M010.c` compared against `M010.d`.

## Migration notes

* **`|k| = latticeNorm k`** throughout, in place of the source's `Real.sqrt (latticeFreqSq k)`.
* **`positivity` is not used near `latticeNorm`.** The source's nonnegativity side goals are
  discharged by `positivity`, which works there because `Real.sqrt _ ^ m` is transparent to it;
  after the re-typing `latticeNorm k ^ m` is an opaque real to an odd power and `positivity` fails.
  Every such goal is supplied by hand from `latticeNorm_nonneg`. Second occurrence of this hazard
  (slice 7's `L4` was the first).
* **`field_coeff_coordSummable` is public here, `private` in the source.** The source keeps
  `FieldBound` as one file, so `M013`'s `field_sub` can see it; the module split puts `field_sub`
  in `Assembly`, and it genuinely needs this fact. Nothing else changed.
* **`coordDerivX_const_mul` lost its `private`** in `ModeDerivatives` for the same reason.
* `ContDiff ℝ ∞`, not `ContDiff ℝ ⊤`: in current Mathlib `⊤ : WithTop ℕ∞` is `ω`. The source's
  `(⊤ : ℕ∞)` *is* `∞` under the coercion, so the two agree; the `.of_le` steps that the source
  closes with `le_top` need a cast here, because `∞ < ω`.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 725-1007 (`M010.e`) at TestProject tag
`phase4-reference` (`d806e17`). Statements verbatim modulo the re-typing and the two visibility
changes above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open PeriodicSynthesis
open scoped BigOperators ContDiff

namespace FieldTrace

noncomputable section

variable {d : ℕ}

/-! ## The coordinate summability class -/

/-- `‖(i kⱼ)ⁿ‖ ≤ |k|ⁿ`, since `‖i kⱼ‖ = |kⱼ| ≤ |k|`. -/
private theorem norm_I_mul_intCast_pow_le (k : LatticeVec d) (j : Fin d) (n : ℕ) :
    ‖(Complex.I * (k j : ℂ)) ^ n‖ ≤ latticeNorm k ^ n := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_intCast_le_latticeNorm k j) n

/-- The list-product factor `∏_{j ∈ L} (i kⱼ)^{βⱼ}` has norm `≤ |k|^{∑_{j ∈ L} βⱼ}`. -/
private theorem norm_listProd_factor_le (k : LatticeVec d) (β : Fin d → ℕ) (L : List (Fin d)) :
    ‖(L.map (fun j => (Complex.I * (k j : ℂ)) ^ β j)).prod‖
      ≤ latticeNorm k ^ ((L.map β).sum) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, pow_add, norm_mul]
    exact mul_le_mul (norm_I_mul_intCast_pow_le k j (β j)) ih (norm_nonneg _)
      (pow_nonneg (latticeNorm_nonneg k) _)

/-- **The class is closed under the multiplications the induction performs.** If `c` is summable
against every polynomial weight and `P` is bounded by `|k|^M`, then so is `c · P`: the comparison
shifts the weight from `m` to `M + m`. -/
private theorem coordSummable_mul {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k => ‖c k‖ * latticeNorm k ^ m))
    {P : LatticeVec d → ℂ} {M : ℕ} (hP : ∀ k, ‖P k‖ ≤ latticeNorm k ^ M) :
    ∀ m : ℕ, Summable (fun k => ‖c k * P k‖ * latticeNorm k ^ m) := by
  intro m
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (latticeNorm_nonneg k) m))
    (fun k => ?_) (hS (M + m))
  rw [norm_mul]
  calc ‖c k‖ * ‖P k‖ * latticeNorm k ^ m
      ≤ ‖c k‖ * latticeNorm k ^ M * latticeNorm k ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hP k) (norm_nonneg _))
          (pow_nonneg (latticeNorm_nonneg k) m)
    _ = ‖c k‖ * latticeNorm k ^ (M + m) := by rw [pow_add]; ring

/-! ## One coordinate derivative through the `tsum` -/

/-- One coordinate derivative of a single scaled mode: `∂_{xⱼ} (c e_k) = (c · i kⱼ) e_k`. -/
private theorem coordDerivX_const_mul_fourierMode (c : ℂ) (k : LatticeVec d) (j : Fin d) :
    coordDerivX j (fun x : X d => c * fourierMode k x)
      = fun x : X d => (c * (Complex.I * (k j : ℂ))) * fourierMode k x := by
  rw [coordDerivX_const_mul j c (fourierMode_differentiable k), coordDerivX_fourierMode]
  funext x; ring

/-- **The single coordinate step.** For a coefficient family in the class,

    ∂_{xⱼ} (∑'_k c k · e_k) = ∑'_k (c k · i kⱼ) · e_k.

`fderiv_tsum_apply` commutes the Fréchet derivative with the sum -- its uniform-in-`x` hypothesis is
`M010.b` at order one -- and the resulting series of continuous linear maps is evaluated at
`Pi.single j 1` through `ContinuousLinearMap.map_tsum`, the evaluation being itself continuous
linear. -/
private theorem coordDerivX_tsum_fourierMode {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k => ‖c k‖ * latticeNorm k ^ m)) (j : Fin d) :
    coordDerivX j (fun x : X d => ∑' k, c k * fourierMode k x)
      = fun x : X d => ∑' k, (c k * (Complex.I * (k j : ℂ))) * fourierMode k x := by
  funext x
  have hdiff : ∀ k, Differentiable ℝ (fun y : X d => c k * fourierMode k y) :=
    fun k => (fourierMode_differentiable k).const_mul (c k)
  -- the term derivatives are bounded uniformly in the base point, via `M010.b` at order one
  have hubound : ∀ (k : LatticeVec d) (y : X d),
      ‖fderiv ℝ (fun y : X d => c k * fourierMode k y) y‖
        ≤ ‖c k‖ * fourierModeNormalization d * Cdim d * latticeNorm k := by
    intro k y
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fun z : X d => fourierMode k z) y :=
      ((fourierMode_contDiff k).contDiffAt).of_le (by exact_mod_cast le_top)
    have hsmul1 : (fun y : X d => c k * fourierMode k y)
        = fun y : X d => c k • fourierMode k y := by funext y; rw [smul_eq_mul]
    rw [← norm_iteratedFDeriv_one, hsmul1, iteratedFDeriv_const_smul_apply' hcd1, norm_smul]
    have hfm1 : ‖iteratedFDeriv ℝ 1 (fun z : X d => fourierMode k z) y‖
        ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) ^ 1 :=
      norm_iteratedFDeriv_fourierMode_le 1 k y
    rw [pow_one] at hfm1
    calc ‖c k‖ * ‖iteratedFDeriv ℝ 1 (fun z : X d => fourierMode k z) y‖
        ≤ ‖c k‖ * (fourierModeNormalization d * (Cdim d * latticeNorm k)) :=
          mul_le_mul_of_nonneg_left hfm1 (norm_nonneg _)
      _ = ‖c k‖ * fourierModeNormalization d * Cdim d * latticeNorm k := by ring
  have hu_summ : Summable (fun k =>
      ‖c k‖ * fourierModeNormalization d * Cdim d * latticeNorm k) := by
    have h := (hS 1).mul_left (fourierModeNormalization d * Cdim d)
    refine h.congr (fun k => ?_)
    rw [pow_one]; ring
  -- the series itself converges at the base point (weight `m = 0`)
  have hg0 : Summable (fun k => fourierModeNormalization d * ‖c k‖) := by
    have h := (hS 0).mul_left (fourierModeNormalization d)
    refine h.congr (fun k => ?_)
    rw [pow_zero, mul_one]
  have hf0 : Summable (fun k => c k * fourierMode k x) :=
    Summable.of_norm_bounded hg0 (fun k => by
      rw [norm_mul, norm_fourierMode]; exact le_of_eq (mul_comm _ _))
  have hfderiv_summ : Summable (fun k => fderiv ℝ (fun y : X d => c k * fourierMode k y) x) :=
    Summable.of_norm_bounded hu_summ (fun k => hubound k x)
  rw [coordDerivX_def, fderiv_tsum_apply hu_summ hdiff (fun k y => hubound k y) hf0 x]
  have happly := (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).map_tsum hfderiv_summ
  simp only [ContinuousLinearMap.apply_apply] at happly
  rw [happly]
  refine tsum_congr (fun k => ?_)
  rw [← coordDerivX_def]
  exact congrFun (coordDerivX_const_mul_fourierMode (c k) k j) x

/-- Iterating one axis `n` times multiplies each coefficient by `(i kⱼ)ⁿ`. -/
private theorem coordDerivX_iterate_tsum_fourierMode {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k => ‖c k‖ * latticeNorm k ^ m)) (j : Fin d) (n : ℕ) :
    (coordDerivX j)^[n] (fun x : X d => ∑' k, c k * fourierMode k x)
      = fun x : X d => ∑' k, (c k * (Complex.I * (k j : ℂ)) ^ n) * fourierMode k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hS' : ∀ m : ℕ, Summable (fun k =>
        ‖c k * (Complex.I * (k j : ℂ)) ^ n‖ * latticeNorm k ^ m) :=
      coordSummable_mul hS (fun k => norm_I_mul_intCast_pow_le k j n)
    rw [coordDerivX_tsum_fourierMode
      (c := fun k => c k * (Complex.I * (k j : ℂ)) ^ n) hS' j]
    funext x
    refine tsum_congr (fun k => ?_)
    rw [pow_succ]; ring

/-- Folding over the axes multiplies each coefficient by the running product
`∏_{j ∈ L} (i kⱼ)^{βⱼ}`. -/
private theorem foldr_coordDerivX_tsum_fourierMode {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k => ‖c k‖ * latticeNorm k ^ m)) (β : Fin d → ℕ)
    (L : List (Fin d)) :
    L.foldr (fun j g => (coordDerivX j)^[β j] g)
        (fun x : X d => ∑' k, c k * fourierMode k x)
      = fun x : X d => ∑' k,
          (c k * (L.map (fun j => (Complex.I * (k j : ℂ)) ^ β j)).prod) * fourierMode k x := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, ih]
    have hSL : ∀ m : ℕ, Summable (fun k =>
        ‖c k * (L.map (fun j => (Complex.I * (k j : ℂ)) ^ β j)).prod‖ * latticeNorm k ^ m) :=
      coordSummable_mul hS (fun k => norm_listProd_factor_le k β L)
    rw [coordDerivX_iterate_tsum_fourierMode
      (c := fun k => c k * (L.map (fun j => (Complex.I * (k j : ℂ)) ^ β j)).prod) hSL j (β j)]
    funext x
    refine tsum_congr (fun k => ?_)
    rw [List.map_cons, List.prod_cons]
    ring

/-! ## The field's coefficients lie in the class -/

/-- **The field-coefficient family is summable against every polynomial weight.** `M010.c` compared
with the `M010.d` majorant; the `k = 0` term is zero by `fieldCoeff_zero`, which is where the
punctured-lattice statement of `L4` is paid for.

**Public although the source has it `private`** -- the source keeps `FieldBound` as a single file,
and `M013`'s `field_sub`, now in `Assembly`, needs it across the split. -/
theorem field_coeff_coordSummable {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (a : MixedCoeffField d d) (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) :
    ∀ m : ℕ, Summable (fun k : LatticeVec d =>
      ‖fieldCoeff ε W a t k j‖ * latticeNorm k ^ m) := by
  obtain ⟨C_L3, hC_L3, c, hc, hbound⟩ := coeffFieldMode_bound W q hε hq T hC_W hW
  intro m
  have hsum : Summable (fun k : LatticeVec d =>
      (Cdim d * C_W * C_L3 * mixedL2Norm a)
        * (coeffMajorant ε c γW q k * latticeNorm k ^ m)) :=
    (summable_coeffMajorant_mul_pow q hε hc m).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (latticeNorm_nonneg k) m))
    (fun k => ?_) hsum
  by_cases hk : k = 0
  · subst hk
    have h0 : fieldCoeff ε W a t (0 : LatticeVec d) j = 0 := by rw [fieldCoeff_zero]; rfl
    rw [h0, norm_zero, zero_mul]
    have hconst : (0 : ℝ) ≤ Cdim d * C_W * C_L3 * mixedL2Norm a :=
      mul_nonneg (mul_nonneg (mul_nonneg (Cdim_nonneg d) hC_W.le) hC_L3.le) (mixedL2Norm_nonneg a)
    exact mul_nonneg hconst
      (mul_nonneg (coeffMajorant_nonneg ε c γW q 0) (pow_nonneg (latticeNorm_nonneg 0) m))
  · have hb := hbound a hmeas ha t ht k hk j
    calc ‖fieldCoeff ε W a t k j‖ * latticeNorm k ^ m
        ≤ (Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a) * latticeNorm k ^ m :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg (latticeNorm_nonneg k) m)
      _ = (Cdim d * C_W * C_L3 * mixedL2Norm a)
            * (coeffMajorant ε c γW q k * latticeNorm k ^ m) := by ring

/-- `0 ≤ fieldFrechetMajorant`, needed at the `k = 0` term of `contDiff_tsum`'s hypothesis. -/
private theorem fieldFrechetMajorant_nonneg (ε c γW : ℝ) (q : ℕ)
    (a : MixedCoeffField d d) (m : ℕ) (k : LatticeVec d) :
    0 ≤ fieldFrechetMajorant ε c γW q a m k := by
  rw [fieldFrechetMajorant]
  exact mul_nonneg (mul_nonneg (mul_nonneg (coeffMajorant_nonneg ε c γW q k)
    (mixedL2Norm_nonneg a)) (fourierModeNormalization_nonneg d))
    (pow_nonneg (mul_nonneg (Cdim_nonneg d) (latticeNorm_nonneg k)) m)

/-! ## `M010.e.i` -- smoothness of a component -/

/-- **`M010.e.i`.** Each scalar component `x ↦ E_ε[h](t,x)ⱼ` is `C^N`, for every `N : ℕ∞`.

`contDiff_tsum` with the majorant `(Cdim d · C_W · C_{L3}) · fieldFrechetMajorant`: the per-term
iterated Fréchet derivative is bounded by `M010.b` times the coefficient, and `M010.d` says that
majorant is summable at every order. The scalar coefficient passes through `iteratedFDeriv` by
`iteratedFDeriv_const_smul_apply'`. -/
theorem field_component_contDiff {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (a : MixedCoeffField d d) (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) (N : ℕ∞) :
    ContDiff ℝ N (fun x : X d => field ε W a t x j) := by
  obtain ⟨C_L3, hC_L3, c, hc, hbound⟩ := coeffFieldMode_bound W q hε hq T hC_W hW
  have hfield : (fun x : X d => field ε W a t x j)
      = fun x : X d => ∑' k, fieldCoeff ε W a t k j * fourierMode k x := by
    funext x; exact field_apply ε W a t x j
  rw [hfield]
  refine contDiff_tsum
    (v := fun m k => (Cdim d * C_W * C_L3) * fieldFrechetMajorant ε c γW q a m k)
    (fun k => (contDiff_const.mul (fourierMode_contDiff k)).of_le (by exact_mod_cast le_top))
    (fun m _ => (summable_fieldFrechetMajorant q hε hc a m).mul_left (Cdim d * C_W * C_L3))
    (fun m k x _ => ?_)
  have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (fun y : X d => fourierMode k y) x :=
    ((fourierMode_contDiff k).contDiffAt).of_le (by exact_mod_cast le_top)
  have hsmul : (fun y : X d => fieldCoeff ε W a t k j * fourierMode k y)
      = fun y : X d => fieldCoeff ε W a t k j • fourierMode k y := by
    funext y; rw [smul_eq_mul]
  rw [hsmul, iteratedFDeriv_const_smul_apply' hcd, norm_smul]
  by_cases hk : k = 0
  · subst hk
    have h0 : fieldCoeff ε W a t (0 : LatticeVec d) j = 0 := by rw [fieldCoeff_zero]; rfl
    rw [h0, norm_zero, zero_mul]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Cdim_nonneg d) hC_W.le) hC_L3.le)
      (fieldFrechetMajorant_nonneg ε c γW q a m 0)
  · have hb := hbound a hmeas ha t ht k hk j
    have hfm := norm_iteratedFDeriv_fourierMode_le m k x
    calc ‖fieldCoeff ε W a t k j‖ * ‖iteratedFDeriv ℝ m (fun y : X d => fourierMode k y) x‖
        ≤ (Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a)
            * (fourierModeNormalization d * (Cdim d * latticeNorm k) ^ m) :=
          mul_le_mul hb hfm (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Cdim_nonneg d) hC_W.le) hC_L3.le)
              (coeffMajorant_nonneg ε c γW q k)) (mixedL2Norm_nonneg a))
      _ = (Cdim d * C_W * C_L3) * fieldFrechetMajorant ε c γW q a m k := by
          rw [fieldFrechetMajorant]; ring

/-! ## `M010.e.ii` -- the coordinate termwise identity -/

/-- **`M010.e.ii`.** The coordinate derivatives of the field are computed termwise:

    ∂_x^β E_ε[h](t,x)ⱼ = ∑'_k Ê_ε[h](t,k)ⱼ • ∂_x^β e_k(x),

for every multi-index `β`. Induction along the `iteratedCoordDerivX` fold, with the field's
coefficients supplied to the fold by `field_coeff_coordSummable` and the per-mode closed form by
`M010.a.3`. **This is the identity the `W^{N,∞}` bound estimates.** -/
theorem iteratedCoordDerivX_field_eq_tsum {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (a : MixedCoeffField d d) (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) (β : Fin d → ℕ)
    (x : X d) :
    iteratedCoordDerivX β (fun x : X d => field ε W a t x j) x
      = ∑' k : LatticeVec d,
          fieldCoeff ε W a t k j • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x := by
  have hS := field_coeff_coordSummable W q hε hq T hC_W hW a hmeas ha t ht j
  have hfield : (fun x : X d => field ε W a t x j)
      = fun x : X d => ∑' k, fieldCoeff ε W a t k j * fourierMode k x := by
    funext y; exact field_apply ε W a t y j
  rw [iteratedCoordDerivX_def, hfield,
    foldr_coordDerivX_tsum_fourierMode hS β (List.finRange d)]
  refine tsum_congr (fun k => ?_)
  rw [iteratedCoordDerivX_fourierMode, smul_eq_mul, ← Fin.prod_univ_def]
  ring

/-! ## The regularizer-free forms

The same two mechanisms at an **arbitrary** coefficient family `c : ℤ^d → ℂ`, with the summability
class `∀ m, Summable (‖c ·‖·|·|^m)` supplied as a hypothesis rather than derived from a
regularized datum. `field_component_contDiff` and `iteratedCoordDerivX_field_eq_tsum` above are
these two at `c = Ê_ε[h](t,·)ⱼ`, with `field_coeff_coordSummable` discharging the hypothesis.

They are what `lem:P15-field` Step 4 needs: the P15 field bound's whole point is that its constant
does not mention `ε`, so it cannot be routed through `coeffMajorant`, which does. -/

/-- **Smoothness of a lattice Fourier series, from polynomial summability of its coefficients.**

`contDiff_tsum` against the majorant `‖c k‖·(2π)^{-d/2}·(√d·|k|)^m`, which is summable at every
order `m` by hypothesis. The regularizer-free form of `field_component_contDiff`. -/
theorem contDiff_inverseFourierSeries {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k : LatticeVec d => ‖c k‖ * latticeNorm k ^ m)) (N : ℕ∞) :
    ContDiff ℝ N (fun x : X d => inverseFourierSeries c x) := by
  have hrw : (fun x : X d => inverseFourierSeries c x)
      = fun x : X d => ∑' k : LatticeVec d, c k * fourierMode k x := rfl
  rw [hrw]
  refine contDiff_tsum
    (v := fun m k => (fourierModeNormalization d * Cdim d ^ m) * (‖c k‖ * latticeNorm k ^ m))
    (fun k => (contDiff_const.mul (fourierMode_contDiff k)).of_le (by exact_mod_cast le_top))
    (fun m _ => (hS m).mul_left _) (fun m k x _ => ?_)
  have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (fun y : X d => fourierMode k y) x :=
    ((fourierMode_contDiff k).contDiffAt).of_le (by exact_mod_cast le_top)
  have hsmul : (fun y : X d => c k * fourierMode k y)
      = fun y : X d => c k • fourierMode k y := by
    funext y; rw [smul_eq_mul]
  rw [hsmul, iteratedFDeriv_const_smul_apply' hcd, norm_smul]
  calc ‖c k‖ * ‖iteratedFDeriv ℝ m (fun y : X d => fourierMode k y) x‖
      ≤ ‖c k‖ * (fourierModeNormalization d * (Cdim d * latticeNorm k) ^ m) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fourierMode_le m k x) (norm_nonneg _)
    _ = (fourierModeNormalization d * Cdim d ^ m) * (‖c k‖ * latticeNorm k ^ m) := by
        rw [mul_pow]; ring

/-- **Termwise coordinate differentiation of a lattice Fourier series.**

    ∂_x^β (∑'_k c_k e_k)(x) = ∑'_k c_k · ∂_x^β e_k(x) ,

for every multi-index `β`, under the same polynomial-summability class. The regularizer-free form
of `iteratedCoordDerivX_field_eq_tsum`. -/
theorem iteratedCoordDerivX_inverseFourierSeries_eq_tsum {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k : LatticeVec d => ‖c k‖ * latticeNorm k ^ m))
    (β : Fin d → ℕ) (x : X d) :
    iteratedCoordDerivX β (fun x : X d => inverseFourierSeries c x) x
      = ∑' k : LatticeVec d, c k • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x := by
  have hrw : (fun x : X d => inverseFourierSeries c x)
      = fun x : X d => ∑' k : LatticeVec d, c k * fourierMode k x := rfl
  rw [iteratedCoordDerivX_def, hrw, foldr_coordDerivX_tsum_fourierMode hS β (List.finRange d)]
  refine tsum_congr (fun k => ?_)
  rw [iteratedCoordDerivX_fourierMode, smul_eq_mul, ← Fin.prod_univ_def]
  ring

end

end FieldTrace
