import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

example (x : ℝ) (hx : 1 ≤ x) :
    sqPhotonTail 1 x = sqPhotonTail 1 1 -
      ∫ e in (1 : ℝ)..x, planckPhotonSpectrum 1 e :=
  planckPhotonTail_interval_representation 1 1 (by norm_num) (by norm_num) x hx

example (g : ℝ) (hg : 0 < g) :
    HasDerivWithinAt (sqPhotonTail 1) (-planckPhotonSpectrum 1 g) (Ici g) g :=
  planckPhotonTail_hasDerivAt 1 g (by norm_num) hg

end Coelestis.MaterialsResponse
