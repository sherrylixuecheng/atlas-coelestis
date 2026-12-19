import Coelestis.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-! # Positive-temperature example and zero-voltage check. -/
set_option autoImplicit false
namespace Coelestis.MaterialsResponse

open Filter MeasureTheory Set
open scoped Topology

example : IntegrableOn (planckPhotonSpectrum 1) (Ioi 2) :=
  planck_photonSpectrum_integrableOn 1 2 (by norm_num) (by norm_num)

example : Tendsto (fun c => spectralWindowEfficiency 2 1 c 1 1 1 (1, 0)) atTop (𝓝 0) := by
  simpa using spectralWindowEfficiency_tendsto 2 1 1 1 1 1 0
    (by norm_num) (by norm_num) (by norm_num)

end Coelestis.MaterialsResponse
