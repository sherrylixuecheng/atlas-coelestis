import Coelestis.MaterialsResponse.ShockleyQueisserTwoSidedDerivative

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

#check planckPhotonTail_hasDerivAt_twoSided
#check sqPower_hasDerivAt_gap_twoSided
#check sq_global_gap_endpoint_or_interior_stationarity_unconditional

example (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (g = 0 ∨
        gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) := by
  exact sq_global_gap_endpoint_or_interior_stationarity_unconditional
    source cell gain emission hs hc hg he

end Coelestis.MaterialsResponse
