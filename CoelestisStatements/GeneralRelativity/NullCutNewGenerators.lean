import CoelestisStatements.GeneralRelativity.CompleteNullCongruenceArea
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Later null cuts with additional generators (GR-27 supplement)

Keep the old generators labeled by their first cut and allow a separately
measured cohort of new generators on the later cut. The later cut measure
is the sum of the two pushed-forward reference measures. Its area splits
into a transported old contribution and a nonnegative new contribution.
Raychaudhuri focusing on the old generators then gives the area inequality.
Geometric realization of the cut decomposition and causal horizon regularity
are inputs outside this theorem.
-/

open MeasureTheory Set

namespace Coelestis.GeneralRelativity

set_option autoImplicit false


/-- An added cohort with nonnegative area cannot reduce the later cut area. -/
theorem null_cut_area_le_with_new_generators
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (old : X → Z) (new : Y → Z)
    (hOld : MeasurableEmbedding old) (hNew : MeasurableEmbedding new)
    (ρ : Z → ℝ) (J θ θ' : X → ℝ → ℝ) (t : X → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x, 0 ≤ t x)
    (hExpansion : ∀ x s, 0 ≤ s → HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x s, 0 ≤ s → θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x s, s ∈ Ioo 0 (t x) → 0 ≤ J x s)
    (hTransport : ∀ x s, s ∈ Ioo 0 (t x) → HasDerivAt (J x) (θ x s * J x s) s)
    (hFirst : Integrable (fun x => J x 0) μ)
    (hLaterOld : Integrable (fun x => J x (t x)) μ)
    (hOldPullback : ∀ x, ρ (old x) = J x (t x))
    (hLaterNew : Integrable (fun y => ρ (new y)) ν)
    (hNewNonnegative : ∀ y, 0 ≤ ρ (new y)) :
    (∫ x, J x 0 ∂μ) ≤ ∫ z, ρ z ∂(μ.map old + ν.map new) := by
  have hOldIntegrable : Integrable ρ (μ.map old) := by
    apply hOld.integrable_map_iff.mpr
    rw [show ρ ∘ old = (fun x => J x (t x)) from funext hOldPullback]
    exact hLaterOld
  have hNewIntegrable : Integrable ρ (ν.map new) :=
    hNew.integrable_map_iff.mpr hLaterNew
  rw [integral_add_measure hOldIntegrable hNewIntegrable,
    hOld.integral_map, hNew.integral_map]
  simp_rw [hOldPullback]
  have hOldLe := null_cut_area_le_of_future_regular μ J θ θ' t hm hLater hExpansion
    hRaychaudhuri hDensity hNonnegative hTransport hFirst hLaterOld
  exact hOldLe.trans (le_add_of_nonneg_right (integral_nonneg hNewNonnegative))
end Coelestis.GeneralRelativity
