import CoelestisStatements.MaterialsResponse.ShockleyQueisserSpectralWindow
import Mathlib

/-!
# MR-15 · Infinite upper spectral cutoff at positive band gap

For positive temperature and band gap, the denominator of the Planck
photon-number spectrum can be factored to bound the integrand by a
constant times energy squared times a decaying exponential. The
infinite-range generation and dark-current integrals are therefore
finite, and the radiative diode efficiency at a fixed band gap and
voltage converges as the upper cutoff tends to infinity.
Optimization on unbounded parameter ranges and numerical maximizers
are outside this result.
-/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

open Filter MeasureTheory Set
open scoped Topology

/-- Above any positive band gap the Planck photon-number spectrum is integrable. -/
theorem planck_photonSpectrum_integrableOn (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    IntegrableOn (planckPhotonSpectrum T) (Ioi g) := by
  sorry

/-- Removing the upper cutoff gives the half-line spectral integral. -/
theorem planck_photonSpectrum_window_tendsto (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    Tendsto (fun c => ∫ e in g..c, planckPhotonSpectrum T e) atTop
      (𝓝 (∫ e in Ioi g, planckPhotonSpectrum T e)) := by
  sorry

/-- Pointwise convergence of the radiative diode efficiency with its full photon spectra. -/
theorem spectralWindowEfficiency_tendsto (source cell gain emission incident g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hg : 0 < g) :
    Tendsto (fun c => spectralWindowEfficiency source cell c gain emission incident (g, v)) atTop
      (𝓝 (v * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
        emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp v - 1)) / incident)) := by
  sorry

end Coelestis.MaterialsResponse
