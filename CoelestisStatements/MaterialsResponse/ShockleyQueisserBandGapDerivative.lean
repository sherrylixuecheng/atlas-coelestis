import CoelestisStatements.MaterialsResponse.ShockleyQueisserGlobalMaximum
import CoelestisStatements.MaterialsResponse.PlanckPhotonTailIntervalRepresentation

/-!
# MR-15 · Band-gap derivative of the radiative diode power

At a positive band gap and positive source and cell temperatures, the photon-tail
FTC gives the exact derivative of the fixed-voltage detailed-balance power with
respect to the band gap.  This contract covers the finite-gap, fixed-voltage
derivative and does not assert an envelope theorem or optimality of the gap.
Human route: Shockley--Queisser detailed balance,
https://pubs.aip.org/aip/jap/article/32/3/510/505950/Detailed-Balance-Limit-of-Efficiency-of-p-n.
-/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse
open Set

/-- Derivative of the fixed-voltage Shockley–Queisser power with respect to gap. -/
theorem sqPower_hasDerivAt_gap (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) :
    HasDerivWithinAt (fun b : ℝ => sqPower source cell gain emission b v)
      (v * (-gain * planckPhotonSpectrum source g +
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) (Ici g) g := by
  sorry

theorem sqPower_gap_stationarity_of_critical
    (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) (hv : 0 < v)
    (hCritical : v * (-gain * planckPhotonSpectrum source g +
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) = 0) :
    gain * planckPhotonSpectrum source g =
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1) := by
  sorry

end Coelestis.MaterialsResponse
