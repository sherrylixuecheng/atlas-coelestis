import Mathlib
import LandauDamping.Limit.FieldModeSum

/-!
# R8 Stage 1b — the weighted fibre of `weightedCoeffSq`, at a general mixed weight

`Limit/FieldModeSum.lean` already reads the fibres of `weightedCoeffSq` at the **bare Sobolev**
weight `⟨k,η⟩^P` (`fibreSq`, `lintegral_fibre_eq`, `summable_fibreSq_and_tsum`), and it reads them
in one direction only: from fibrewise integrability *up* to the total mass.  Closing
`MATH-R8-limitCoeffRep-pointwise-decay` needs both generalisations at once.

* **A general weight.**  The Gevrey-weighted control this project actually carries is
  `gevreyNormB`, i.e. `weightedCoeffSq` at `Ψ_{σ+1,λ(t),s}`, and the sup embedding
  `FieldTrace.fiber_sup_le_moment_sum_on` consumes `√(∫(Ψ·‖a_α(k,·)‖)²)` at exactly that weight.
  Nothing below uses any property of the weight beyond nonnegativity and measurability, so
  everything is stated for an arbitrary `MixedWeight d d`.

* **The other direction.**  The new statement is
  `integrable_weightedFibre_of_weightedCoeffSq_ne_top`: a *finite total* mass forces **every**
  fibre into `L²`, not merely almost every fibre.  That is not a general measure-theoretic fact —
  it is true here because the lattice slot of `coeffMeasure` carries **counting** measure, so each
  fibre is one term of a nonnegative `tsum` and is bounded by the whole (`ENNReal.le_tsum`).  It
  is what turns `RegClass.hfin`'s Gevrey finiteness — which is stated as a total, not fibrewise —
  into the `hL2` slot of the sup embedding.

## Interval and regime

No time variable, no horizon, no regularization scale: these are statements about one coefficient
field, one weight and one lattice mode.  `hfin` is required exactly where an `ENNReal.toReal` is
taken (`⊤.toReal = 0` would otherwise make the inequality false).

## Promotion

`weightedFibreSq` and the three lemmas about it mention no Landau-damping object; they belong
beside `weightedCoeffSq` in `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSq.lean`.  They
are stated here to keep this packet to its own subtree; register entry
`PROM-R8-weighted-fibre-general`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The weighted fibre mass -/

/-- The `W`-weighted fibre `L²` mass of a mixed coefficient field at one lattice mode:
`∫_η (W(k,η)·‖b(k,η)‖)² dη`.  At `W = ⟨k,·⟩^P` this is `Limit.fibreSq`. -/
def weightedFibreSq (W : MixedWeight d d) (b : MixedCoeffField d d) (k : LatticeVec d) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), (W k ξ * ‖b k ξ‖) ^ 2

theorem weightedFibreSq_def (W : MixedWeight d d) (b : MixedCoeffField d d) (k : LatticeVec d) :
    weightedFibreSq W b k = ∫ ξ : EuclideanSpace ℝ (Fin d), (W k ξ * ‖b k ξ‖) ^ 2 := rfl

/-- Unconditional: the integrand is a square, and a Bochner integral of a nonnegative function is
nonnegative even when the function is not integrable (the junk value is `0`). -/
theorem weightedFibreSq_nonneg (W : MixedWeight d d) (b : MixedCoeffField d d)
    (k : LatticeVec d) : 0 ≤ weightedFibreSq W b k :=
  integral_nonneg fun ξ => by positivity

/-! ## The fibre of the `ℝ≥0∞` functional -/

/-- The `k`-th fibre of `weightedCoeffSq` is at most the whole, because the lattice slot of
`coeffMeasure` is **counting** measure: the functional is a `tsum` of nonnegative terms and this
is one of them. -/
theorem lintegral_weightedFibre_le (W : MixedWeight d d) (b : MixedCoeffField d d)
    (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (W k η) ^ 2 * ‖mixedCoeffUncurry b (k, η)‖ₑ ^ 2)
      ≤ weightedCoeffSq W (mixedCoeffUncurry b) :=
  le_tsum (fun j : LatticeVec d => ∫⁻ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (W j η) ^ 2 * ‖mixedCoeffUncurry b (j, η)‖ₑ ^ 2) k

/-- At a nonnegative weight the `ℝ≥0∞` fibre is `ENNReal.ofReal` of the real fibre mass, once the
fibre is integrable.  The general-weight form of `Limit.lintegral_fibre_eq`. -/
theorem lintegral_weightedFibre_eq {W : MixedWeight d d} (hW : ∀ k η, 0 ≤ W k η)
    (b : MixedCoeffField d d) (k : LatticeVec d)
    (hint : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖b k ξ‖) ^ 2)) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (W k η) ^ 2 * ‖mixedCoeffUncurry b (k, η)‖ₑ ^ 2)
      = ENNReal.ofReal (weightedFibreSq W b k) := by
  rw [weightedFibreSq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ξ => by positivity)]
  refine lintegral_congr fun η => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (hW k η), ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  rfl

/-! ## The two transfers -/

/-- **Every fibre, not almost every fibre.**  A finite total weighted mass forces the weighted
`L²` integrability of the fibre at *each* lattice mode.

This is the statement `RegClass.hfin`'s Gevrey conjunct has to be turned into before the sup
embedding will accept it, and it is available only because the lattice slot of `coeffMeasure`
carries counting measure — `lintegral_weightedFibre_le`.  Under a diffuse lattice measure the
conclusion would hold only almost everywhere in `k`, which is useless for a pointwise bound. -/
theorem integrable_weightedFibre_of_weightedCoeffSq_ne_top {W : MixedWeight d d}
    (hW : ∀ k η, 0 ≤ W k η) (hWmeas : ∀ k, Measurable (W k))
    {b : MixedCoeffField d d} (k : LatticeVec d)
    (hbmeas : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : weightedCoeffSq W (mixedCoeffUncurry b) ≠ ⊤) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖b k ξ‖) ^ 2) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖b k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((hWmeas k).aestronglyMeasurable).mul hbmeas.norm).pow 2
  refine ⟨hmeas, ?_⟩
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖(W k ξ * ‖b k ξ‖) ^ 2‖ₑ
        = ENNReal.ofReal (W k ξ) ^ 2 * ‖mixedCoeffUncurry b (k, ξ)‖ₑ ^ 2 := by
    intro ξ
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W k ξ * ‖b k ξ‖) ^ 2),
      mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (hW k ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    rfl
  have hlt : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖(W k ξ * ‖b k ξ‖) ^ 2‖ₑ) < ⊤ := by
    have hrw : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖(W k ξ * ‖b k ξ‖) ^ 2‖ₑ)
        = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (W k η) ^ 2 * ‖mixedCoeffUncurry b (k, η)‖ₑ ^ 2 :=
      lintegral_congr hpt
    rw [hrw]
    exact lt_of_le_of_lt (lintegral_weightedFibre_le W b k) (lt_top_iff_ne_top.mpr hfin)
  exact hlt

/-- **The fibre `L²` norm is at most the total weighted norm.**  This is the inequality the sup
embedding's right-hand side is capped by: one summand of `weightedCoeffSq` cannot exceed the whole.

`hfin` is not optional — `(⊤ : ℝ≥0∞).toReal = 0`, so at an infinite total mass the right-hand side
collapses to `0` while the left-hand side need not. -/
theorem sqrt_weightedFibreSq_le {W : MixedWeight d d} (hW : ∀ k η, 0 ≤ W k η)
    {b : MixedCoeffField d d} (k : LatticeVec d)
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖b k ξ‖) ^ 2))
    (hfin : weightedCoeffSq W (mixedCoeffUncurry b) ≠ ⊤) :
    Real.sqrt (weightedFibreSq W b k)
      ≤ Real.sqrt (weightedCoeffSq W (mixedCoeffUncurry b)).toReal := by
  refine Real.sqrt_le_sqrt ?_
  have hle : ENNReal.ofReal (weightedFibreSq W b k)
      ≤ weightedCoeffSq W (mixedCoeffUncurry b) := by
    rw [← lintegral_weightedFibre_eq hW b k hint]
    exact lintegral_weightedFibre_le W b k
  have h := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (weightedFibreSq_nonneg W b k)] at h

end

end Limit

end LandauDamping
