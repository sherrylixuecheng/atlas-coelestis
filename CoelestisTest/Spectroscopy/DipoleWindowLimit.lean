import Coelestis.Spectroscopy.DipoleWindowLimit

/-! Known-answer examples for Spectroscopy/DipoleWindowLimit. -/
set_option autoImplicit false
namespace Coelestis.Spectroscopy
open Filter MeasureTheory
open scoped Topology FourierTransform

example (n : ℕ) : dipoleLagWindow n 0 = 1 := by simp [dipoleLagWindow]
example : dipoleLagWindow 3 (-2) = 1 / 2 := by norm_num [dipoleLagWindow]
example (ν : ℝ) : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (𝓕 (fun _ : ℝ => (0 : ℂ)) ν)) := by
  simpa using dipole_lag_spectrum_limit (C := fun _ => 0) (by simp) ν

end Coelestis.Spectroscopy
