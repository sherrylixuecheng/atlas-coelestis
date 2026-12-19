import Mathlib

/-!
# MR-15 · Uniform large-band-gap power bound from a photon moment

An affine upper bound on the admissible voltage and an integrable
first energy moment of the incident photon spectrum bound output
power by a spectral tail independent of voltage. That tail tends
to zero as the band gap diverges. The hypotheses apply to other
nonnegative spectra as well. The affine open-circuit estimate for
the two-temperature Planck model and numerical optimization remain
separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

theorem radiative_band_gap_power_tail (s : ℝ → ℝ) (a b g₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg₀ : 0 ≤ g₀)
    (hs : ∀ e, g₀ ≤ e → 0 ≤ s e)
    (hInt : IntegrableOn s (Ioi g₀))
    (hMom : IntegrableOn (fun e => (a + b * e) * s e) (Ioi g₀))
    (v d : ℝ → ℝ) (hv : ∀ g, g₀ ≤ g → 0 ≤ v g ∧ v g ≤ a + b * g)
    (hd : ∀ g, g₀ ≤ g → 0 ≤ d g)
    (hOut : ∀ g, g₀ ≤ g →
      0 ≤ v g * ((∫ e in Ioi g, s e) - d g * (Real.exp (v g) - 1))) :
    Tendsto (fun g => v g * ((∫ e in Ioi g, s e) - d g * (Real.exp (v g) - 1)))
      atTop (𝓝 0) := by
  sorry

end Coelestis.MaterialsResponse
