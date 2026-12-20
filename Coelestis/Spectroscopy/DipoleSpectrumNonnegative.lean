import Coelestis.Spectroscopy.DipoleAutocorrelation

/-!
# SP-13 · Nonnegative deterministic dipole line spectrum

This closes the positivity bridge from the dipole autocorrelation to its Fourier
line shape. The autocorrelation identity already identifies the transform with
the squared Fourier magnitude. The statement records the resulting real,
nonnegative spectral density under the explicit integrability hypothesis.
The stochastic stationarity and Kubo reduction remain separate assumptions.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- The Fourier line shape of an integrable dipole autocorrelation has
nonnegative real part, with the exact squared-magnitude value. -/
theorem dipoleAutocorrelation_spectrum_nonnegative {f : ℝ → ℂ}
    (hf : Integrable f) (ν : ℝ) :
    0 ≤ (𝓕 (dipoleAutocorrelation f) ν).re ∧
      (𝓕 (dipoleAutocorrelation f) ν).re = ‖𝓕 f ν‖ ^ 2 := by
  rw [fourier_dipoleAutocorrelation hf ν]
  constructor
  · positivity
  · simp

end Coelestis.Spectroscopy
