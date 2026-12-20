import Mathlib.Analysis.Fourier.Convolution

/-! SP-13 statement: nonnegative deterministic dipole line spectrum. -/
set_option autoImplicit false
namespace Coelestis.Spectroscopy
noncomputable def dipoleAutocorrelation (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f s * star (f (s - t))
 theorem dipoleAutocorrelation_spectrum_nonnegative {f : ℝ → ℂ}
    (hf : Integrable f) (ν : ℝ) :
    0 ≤ (𝓕 (dipoleAutocorrelation f) ν).re ∧
      (𝓕 (dipoleAutocorrelation f) ν).re = ‖𝓕 f ν‖ ^ 2 := by sorry
end Coelestis.Spectroscopy
