import CoelestisStatements.MaterialsResponse.PlanckPhotonTailFTC

/-! MR-15 · Improper Planck-tail decomposition at a positive gap. -/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

theorem planckPhotonTail_interval_representation (T g : ℝ)
    (hT : 0 < T) (hg : 0 < g) :
    ∀ x ∈ Ici g, sqPhotonTail T x = sqPhotonTail T g -
      ∫ e in g..x, planckPhotonSpectrum T e := by
  sorry

theorem planckPhotonTail_hasDerivAt (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g := by
  sorry

end Coelestis.MaterialsResponse
