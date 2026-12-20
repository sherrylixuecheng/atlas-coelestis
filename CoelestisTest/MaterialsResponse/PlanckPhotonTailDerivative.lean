import Coelestis.MaterialsResponse.PlanckPhotonTailDerivative

set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse

example : ContinuousOn (planckPhotonSpectrum 1) (Ici 1) :=
  continuousOn_planckPhotonSpectrum 1 1 (by norm_num) (by norm_num)

example : ContinuousOn (sqPhotonTail 1) (Ici 0) :=
  (planckPhotonTail_properties 1 (by norm_num)).1

example : AntitoneOn (sqPhotonTail 1) (Ici 0) :=
  (planckPhotonTail_properties 1 (by norm_num)).2.1

example : 0 < sqPhotonTail 1 0 :=
  (planckPhotonTail_properties 1 (by norm_num)).2.2 0 le_rfl

end Coelestis.MaterialsResponse
