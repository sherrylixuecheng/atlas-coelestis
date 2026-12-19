/-
# `eq:P11-sup` summed over modes (P11 item 11b)

Item 11a bounds the weighted fiber at a single velocity frequency. This file takes the `k`-wise
supremum and sums over the lattice, landing on `weightedCoeffSq` — the uncurried `CoeffIndex`
carrier the rest of the packet measures data in. That crossing is `MATH-P09-carrier-seam`.

Everything here is `ℝ≥0∞`-valued, which is deliberate: `⨆` and `∑'` in `ℝ≥0∞` have **no junk
value**, so unlike item 11a's `√(∫ …)` right side no integrability hypothesis is needed to make the
*statement* meaningful. (`hL2` still appears, because item 11a needs it.)

**The `ℓ²` triangle inequality used here is Mathlib's, over the counting measure.** The finite sum is
over the moment index `α` and the `ℓ²` variable is the mode `k`, so what is needed is Minkowski for a
**finite** family of functions on `(LatticeVec d, count)` — `ENNReal.lintegral_Lp_add_le` two terms at
a time, with `lintegral_count` turning each `∫⁻ ∂count` into a `∑'`. `Base/CountableMinkowskiL2.lean`
is *not* the tool: its `eLpNorm_two_tsum_le` sums a countable family indexed by `ℕ` in the `L²` of a
fixed measure, i.e. it puts the `tsum` on the family index, which is the opposite assignment.
-/
import Mathlib
import LandauDamping.Base.GevreySymbol.MomentSup

open MeasureTheory
open CylinderFourier
open CoordSobolev
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal
open scoped ContDiff

namespace FieldTrace

variable {d : ℕ}

/-! ## Two `ℝ≥0∞` devices -/

theorem enn_rpow_two (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-- `ENNReal.ofReal (√ M.toReal) = M ^ (1/2)` for **finite** `M`.

The finiteness is essential and is the reason every consumer of `weightedCoeffSq` carries it
(`SmallData.finite`, item 19's `hfin`): at `M = ⊤` the left side is `0` (because `⊤.toReal = 0`) and
the right side is `⊤`. This is the bridge between the `ℝ≥0∞` spelling of the moment norms and the
`ℝ`-valued `gevreyNormA`/`gevreyNormB`. -/
theorem ofReal_sqrt_toReal (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt M.toReal) = M ^ ((1 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), ENNReal.ofReal_toReal hM]

/-- **Finite `ℓ²` Minkowski over a countable index, in `ℝ≥0∞`.**

`(∑'_k (∑_{i ∈ s} x i k)²)^{1/2} ≤ ∑_{i ∈ s} (∑'_k (x i k)²)^{1/2}`.

Hypothesis-free beyond the index type being countable and discretely measurable, because in `ℝ≥0∞`
there is nothing to assume: no summability (a divergent `∑'` is `⊤` and the bound is then trivial)
and no measurability (every function from a countable space with measurable singletons is
measurable). Proved by `Finset` induction on `ENNReal.lintegral_Lp_add_le` at `p = 2` over
`Measure.count`, with `lintegral_count` translating each side. -/
theorem rpow_tsum_sq_finset_sum_le {ι K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    [Countable K] (s : Finset ι) (x : ι → K → ℝ≥0∞) :
    (∑' k : K, (∑ i ∈ s, x i k) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ∑ i ∈ s, (∑' k : K, (x i k) ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
      have hstep : (∑' k : K, (x i k + ∑ j ∈ s, x j k) ^ 2) ^ ((1 : ℝ) / 2)
          ≤ (∑' k : K, (x i k) ^ 2) ^ ((1 : ℝ) / 2)
            + (∑' k : K, (∑ j ∈ s, x j k) ^ 2) ^ ((1 : ℝ) / 2) := by
        have hf : AEMeasurable (fun k : K => x i k) (Measure.count : Measure K) :=
          (measurable_of_countable _).aemeasurable
        have hg : AEMeasurable (fun k : K => ∑ j ∈ s, x j k) (Measure.count : Measure K) :=
          (measurable_of_countable _).aemeasurable
        have hmink := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure K))
          (p := 2) hf hg one_le_two
        simp only [Pi.add_apply, enn_rpow_two] at hmink
        rw [lintegral_count, lintegral_count, lintegral_count] at hmink
        simpa using hmink
      calc (∑' k : K, (∑ j ∈ Finset.cons i s hi, x j k) ^ 2) ^ ((1 : ℝ) / 2)
          = (∑' k : K, (x i k + ∑ j ∈ s, x j k) ^ 2) ^ ((1 : ℝ) / 2) := by
            simp only [Finset.sum_cons]
        _ ≤ (∑' k : K, (x i k) ^ 2) ^ ((1 : ℝ) / 2)
              + (∑' k : K, (∑ j ∈ s, x j k) ^ 2) ^ ((1 : ℝ) / 2) := hstep
        _ ≤ (∑' k : K, (x i k) ^ 2) ^ ((1 : ℝ) / 2)
              + ∑ j ∈ s, (∑' k : K, (x j k) ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
        _ = ∑ j ∈ Finset.cons i s hi, (∑' k : K, (x j k) ^ 2) ^ ((1 : ℝ) / 2) := by
            simp only [Finset.sum_cons]

/-- Pulling a constant out of an `ℓ²(ℝ≥0∞)` norm. -/
theorem rpow_tsum_sq_const_mul {K : Type*} (c : ℝ≥0∞) (y : K → ℝ≥0∞) :
    (∑' k : K, (c * y k) ^ 2) ^ ((1 : ℝ) / 2) = c * (∑' k : K, (y k) ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1 : ∀ k : K, (c * y k) ^ 2 = c ^ 2 * (y k) ^ 2 := fun k => mul_pow c (y k) 2
  rw [tsum_congr h1, ENNReal.tsum_mul_left, ← enn_rpow_two c,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
    ← ENNReal.rpow_mul]
  norm_num

/-! ## The Bochner-to-`lintegral` bridge across the weighted moment norm -/

/-- Item 11a's right-hand side, `√(∫ (Ψ‖g‖)²)` in `ℝ`, equals `(∫⁻ Ψ²‖g‖ₑ²)^{1/2}` in `ℝ≥0∞`.

This is where item 11a's `hL2` is spent, and the only place: `ofReal_integral_eq_lintegral_ofReal`
needs the integrand integrable. It is also the reason item 11a *had* to carry `hL2` — without it the
Bochner side is the junk value `0` while this `lintegral` side is `⊤`. -/
theorem ofReal_sqrt_integral_eq_rpow_lintegral (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΨ : ∀ ξ, 0 ≤ Ψ ξ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (Ψ ξ * ‖g ξ‖) ^ 2)) :
    ENNReal.ofReal (Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d), (Ψ ξ * ‖g ξ‖) ^ 2))
      = (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Ψ ξ) ^ 2 * ‖g ξ‖ₑ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((Ψ ξ * ‖g ξ‖) ^ 2) = ENNReal.ofReal (Ψ ξ) ^ 2 * ‖g ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.ofReal_pow (mul_nonneg (hΨ ξ) (norm_nonneg _)), ENNReal.ofReal_mul (hΨ ξ),
      ← ofReal_norm_eq_enorm, mul_pow]
  have hL : ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin d), (Ψ ξ * ‖g ξ‖) ^ 2)
      = ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Ψ ξ) ^ 2 * ‖g ξ‖ₑ ^ 2 := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
    exact lintegral_congr hpt
  rw [Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ξ => by positivity)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), hL]

/-- The `weightedCoeffSq` of a moment field, fiber by fiber. Pure unfolding across the
`MATH-P09-carrier-seam` crossing (curried `MixedCoeffField` to uncurried `CoeffIndex`). -/
theorem weightedCoeffSq_eq_tsum_lintegral (W : MixedWeight d d) (b : MixedCoeffField d d) :
    weightedCoeffSq W (mixedCoeffUncurry b)
      = ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (W k η) ^ 2 * ‖b k η‖ₑ ^ 2 := by
  rw [weightedCoeffSq]
  exact tsum_congr fun k => lintegral_congr fun η => by rw [mixedCoeffUncurry_apply]

/-! ## `lem:P11-sup`, summed -/

/-- **`lem:P11-sup` (`eq:P11-sup`) — P11 item 11b.**

`(∑_k (sup_η Ψ(k,η)|â_k(η)|)²)^{1/2} ≤ C_sup(d,q,μ,p,r) · ∑_{|α| ≤ q} 𝓜(Ψ·â^{(α)})^{1/2}`,

with the right side spelled in the packet's own `weightedCoeffSq` carrier so that item 14's
`SmallData.budget` and item 19's `Ener_eps` can be applied to it directly.

The proof is item 11a plus three `ℝ≥0∞` moves: `iSup_le` (the right side of 11a does not depend on
`η`), pulling `C_sup` out of the `ℓ²(k)` norm, and finite Minkowski in `ℓ²(k)` over the `α`-sum.

⚠ `hL2` is item 11a's added hypothesis, here quantified over modes as well; see that lemma's
docstring for why the statement is false without it. Nothing else is assumed. -/
theorem tsum_fiber_sup_le (q : ℕ) (hq : d < 2 * q) {mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) :
    (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (Csup d q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              weightedCoeffSq (sobolevGevreyWeight r mu p) (mixedCoeffUncurry (a α))
                ^ ((1 : ℝ) / 2) := by
  classical
  -- the per-mode weighted moment norm, in `ℝ≥0∞`
  set Lam : (Fin d → ℕ) → LatticeVec d → ℝ≥0∞ := fun α k =>
    ∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevGevreyWeight r mu p k η) ^ 2 * ‖a α k η‖ₑ ^ 2 with hLam
  -- Step 1: item 11a, in `ℝ≥0∞`, after `iSup_le`
  have hstep1 : ∀ k : LatticeVec d,
      (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖))
        ≤ ENNReal.ofReal (Csup d q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q, (Lam α k) ^ ((1 : ℝ) / 2) := by
    intro k
    refine iSup_le fun η => ?_
    have h11a := fiber_sup_le_moment_sum q hq hmu hp1 a hvel hreg k (hL2 k) η
    refine le_trans (ENNReal.ofReal_le_ofReal h11a) ?_
    rw [ENNReal.ofReal_mul (Csup_pos d q hq mu p r).le,
      ENNReal.ofReal_sum_of_nonneg fun α _ => Real.sqrt_nonneg _]
    refine le_of_eq ?_
    refine congrArg (fun t => ENNReal.ofReal (Csup d q mu p r) * t) ?_
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hLam]
    exact ofReal_sqrt_integral_eq_rpow_lintegral
      (fun ξ => sobolevGevreyWeight r mu p k ξ)
      (fun ξ => sobolevGevreyWeight_nonneg r mu p k ξ) (fun ξ => a α k ξ) (hL2 k α hα)
  -- Step 2: the `ℓ²(k)` norm is monotone, the constant comes out, Minkowski closes
  calc (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (∑' k : LatticeVec d, (ENNReal.ofReal (Csup d q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q, (Lam α k) ^ ((1 : ℝ) / 2)) ^ 2) ^ ((1 : ℝ) / 2) := by
        gcongr with k
        exact hstep1 k
    _ = ENNReal.ofReal (Csup d q mu p r)
          * (∑' k : LatticeVec d, (∑ α ∈ multiIndexLeDeg d q, (Lam α k) ^ ((1 : ℝ) / 2)) ^ 2)
              ^ ((1 : ℝ) / 2) :=
        rpow_tsum_sq_const_mul _ _
    _ ≤ ENNReal.ofReal (Csup d q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              (∑' k : LatticeVec d, ((Lam α k) ^ ((1 : ℝ) / 2)) ^ 2) ^ ((1 : ℝ) / 2) := by
        exact mul_le_mul_right (rpow_tsum_sq_finset_sum_le _ _) _
    _ = ENNReal.ofReal (Csup d q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              weightedCoeffSq (sobolevGevreyWeight r mu p) (mixedCoeffUncurry (a α))
                ^ ((1 : ℝ) / 2) := by
        refine congrArg (fun t => ENNReal.ofReal (Csup d q mu p r) * t) ?_
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsq : ∀ k : LatticeVec d, ((Lam α k) ^ ((1 : ℝ) / 2)) ^ 2 = Lam α k := by
          intro k
          rw [← enn_rpow_two, ← ENNReal.rpow_mul]
          norm_num
        rw [tsum_congr hsq, weightedCoeffSq_eq_tsum_lintegral, hLam]

end FieldTrace
