import Coelestis.MaterialsResponse.ShockleyQueisserBandGapDerivative

set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse

example :
    HasDerivWithinAt (fun b : ℝ => sqPower 2 1 1 1 b 0) 0 (Ici 1) 1 := by
  simpa using
    (sqPower_hasDerivAt_gap 2 1 1 1 1 0 (by norm_num) (by norm_num) (by norm_num))

example (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) (hv : 0 < v)
    (hCritical : v * (-gain * planckPhotonSpectrum source g +
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) = 0) :
    gain * planckPhotonSpectrum source g =
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1) :=
  sqPower_gap_stationarity_of_critical source cell gain emission g v hs hc hg hv hCritical

end Coelestis.MaterialsResponse
