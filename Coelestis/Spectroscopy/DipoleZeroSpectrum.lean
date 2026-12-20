import Coelestis.Spectroscopy.DipoleWindowLimit
namespace Coelestis.Spectroscopy
set_option autoImplicit false
/-- The windowed spectrum of the zero dipole correlation is identically zero. -/
theorem dipole_lag_spectrum_zero (ν : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindow n t : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * t * ν) * I) * (0 : ℂ))) atTop (𝓝 0) := by
  simpa using (dipole_lag_spectrum_limit (C := fun _ : ℝ => (0 : ℂ)) (by fun_prop) ν)
end Coelestis.Spectroscopy
