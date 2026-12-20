import Coelestis.MaterialsResponse.ShockleyQueisserGlobalMaximum
import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation

/-!
# MR-15 · Band-gap derivative of the radiative diode power

At a positive band gap and positive source and cell temperatures, the photon-tail
FTC gives the exact derivative of the fixed-voltage detailed-balance power with
respect to the band gap.  This is the analytic input for a later envelope
argument at an interior optimal band gap.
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
  have hsTail := planckPhotonTail_hasDerivAt_auto source g hs hg
  have hcTail := planckPhotonTail_hasDerivAt_auto cell g hc hg
  unfold sqPower
  have hinner := (hsTail.const_mul gain).sub
    (hcTail.const_mul (emission * (Real.exp v - 1)))
  convert hinner.const_mul v using 1 <;>
    simp only [Pi.sub_apply, Pi.mul_apply, sub_eq_add_neg, mul_add, add_mul,
      mul_assoc, mul_comm, mul_left_comm] <;> (try funext y) <;> ring

theorem sqPower_gap_stationarity_of_critical
    (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) (hv : 0 < v)
    (hCritical : v * (-gain * planckPhotonSpectrum source g +
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) = 0) :
    gain * planckPhotonSpectrum source g =
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1) := by
  have hvne : v ≠ 0 := ne_of_gt hv
  have hz := (mul_eq_zero.mp hCritical).resolve_left hvne
  linarith

end Coelestis.MaterialsResponse
