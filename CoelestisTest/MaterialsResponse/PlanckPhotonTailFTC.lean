import Coelestis.MaterialsResponse.PlanckPhotonTailFTC

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

example (T g C : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hcont : ContinuousOn (planckPhotonSpectrum T) (Ici g))
    (hRep : ∀ x ∈ Ici g, sqPhotonTail T x =
      C - ∫ e in g..x, planckPhotonSpectrum T e) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g :=
  planckPhotonTail_hasDerivAt_of_interval_representation T g C hT hg hcont hRep

end Coelestis.MaterialsResponse
