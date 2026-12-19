import CoelestisStatements.MaterialsResponse.ShockleyQueisserBandGapTail
import CoelestisStatements.MaterialsResponse.ShockleyQueisserDiode
import CoelestisStatements.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-!
# MR-15 · Affine open-circuit bound for the unbounded Planck spectrum

For a gap g ≥ 1, a one-unit window above g gives a lower
bound on dark current proportional to exp(−(g+1)/Tcell).
The incident generation is bounded by the full source tail
above one. The reduced open-circuit voltage is consequently
bounded by a constant plus g/Tcell. This provides the
voltage control needed on the unbounded gap domain.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral Filter
open scoped Topology

namespace Coelestis.MaterialsResponse

private theorem planck_spectrum_nonneg {T e : ℝ} (hT : 0 < T) (he : 0 < e) :
    0 ≤ planckPhotonSpectrum T e := by
  sorry

theorem planck_photon_spectrum_tail_lower {T g : ℝ} (hT : 0 < T) (hg : 1 ≤ g) :
    Real.exp (-(g + 1) / T) ≤ ∫ e in Ioi g, planckPhotonSpectrum T e := by
  sorry

theorem shockley_queisser_open_circuit_affine (source cell gain emission g : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 ≤ gain) (hEmission : 0 < emission)
    (hg : 1 ≤ g) :
    let G := gain * (∫ e in Ioi g, planckPhotonSpectrum source e)
    let D := emission * (∫ e in Ioi g, planckPhotonSpectrum cell e)
    let B := gain * (∫ e in Ioi (1 : ℝ), planckPhotonSpectrum source e)
    0 < D ∧ Real.log (1 + G / D) ≤ Real.log (1 + B / emission) + (g + 1) / cell := by
  sorry

theorem planck_photon_energy_moment_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun e => e * planckPhotonSpectrum T e) (Ioi (1 : ℝ)) := by
  sorry

/-- Large-gap radiative power tends to zero along every nonnegative-voltage
selection that produces nonnegative power. -/
theorem shockley_queisser_planck_power_tendsto_zero (source cell gain emission : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 ≤ gain) (hEmission : 0 < emission)
    (v : ℝ → ℝ) (hv : ∀ g, 1 ≤ g → 0 ≤ v g)
    (hOut : ∀ g, 1 ≤ g →
      0 ≤ v g * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
        emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp (v g) - 1))) :
    Tendsto (fun g => v g * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
      emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp (v g) - 1)))
      atTop (𝓝 0) := by
  sorry

end Coelestis.MaterialsResponse
