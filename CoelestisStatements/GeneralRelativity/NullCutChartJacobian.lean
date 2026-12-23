import CoelestisStatements.GeneralRelativity.CompleteNullCongruenceArea
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# GR-27 · Later null-cut area in injective coordinate charts

Realize the old and new generator cohorts inside a common later-cut chart
as disjoint images of differentiable injective coordinate maps. The
finite-dimensional area formula constructs both measures from the actual
Jacobian times chart area density. On the old domain, Raychaudhuri and
density transport then compare its first-cut area to the full later area.
Existence and injectivity of these horizon charts and regularity of
the event horizon remain separate.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Coelestis.GeneralRelativity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Area of the two cohorts is the sum of the two actual chart Jacobian integrals. -/
theorem null_cut_chart_area_decomposition (μ : Measure V) [IsAddHaarMeasure μ]
    (old new : V → V) (old' new' : V → V →L[ℝ] V) (A B : Set V)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hOldDiff : ∀ x ∈ A, HasFDerivWithinAt old (old' x) A x)
    (hNewDiff : ∀ x ∈ B, HasFDerivWithinAt new (new' x) B x)
    (hOldInj : InjOn old A) (hNewInj : InjOn new B)
    (hDisjoint : Disjoint (old '' A) (new '' B)) (ρ : V → ℝ≥0∞) :
    (∫⁻ x in (old '' A ∪ new '' B), ρ x ∂μ) =
      (∫⁻ x in A, ENNReal.ofReal |(old' x).det| * ρ (old x) ∂μ) +
      ∫⁻ x in B, ENNReal.ofReal |(new' x).det| * ρ (new x) ∂μ := by
  sorry

/-- Nonnegative future expansion gives the area comparison for the later image
union when the transported old-cohort density is its chart Jacobian. -/
theorem null_cut_chart_area_monotone (μ : Measure V) [IsAddHaarMeasure μ]
    (old new : V → V) (old' new' : V → V →L[ℝ] V) (A B : Set V)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hOldDiff : ∀ x ∈ A, HasFDerivWithinAt old (old' x) A x)
    (hNewDiff : ∀ x ∈ B, HasFDerivWithinAt new (new' x) B x)
    (hOldInj : InjOn old A) (hNewInj : InjOn new B)
    (hDisjoint : Disjoint (old '' A) (new '' B)) (ρ : V → ℝ≥0∞)
    (J θ θ' : V → ℝ → ℝ) (t : V → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x ∈ A, 0 ≤ t x)
    (hExpansion : ∀ x ∈ A, ∀ s ≥ 0, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x ∈ A, ∀ s ≥ 0, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x ∈ A, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), 0 ≤ J x s)
    (hTransport : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), HasDerivAt (J x) (θ x s * J x s) s)
    (hPullback : ∀ x ∈ A, ENNReal.ofReal (J x (t x)) =
      ENNReal.ofReal |(old' x).det| * ρ (old x)) :
    (∫⁻ x in A, ENNReal.ofReal (J x 0) ∂μ) ≤ ∫⁻ x in (old '' A ∪ new '' B), ρ x ∂μ := by
  sorry

end Coelestis.GeneralRelativity
