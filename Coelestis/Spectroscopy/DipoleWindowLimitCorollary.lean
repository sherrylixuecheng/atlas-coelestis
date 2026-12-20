import Coelestis.Spectroscopy.DipoleWindowLimit
namespace Coelestis.Spectroscopy
set_option autoImplicit false
/-- The rectangular lag window has the normalized pointwise limit one. -/
theorem dipoleLagWindow_tendsto_one (t : ℝ) :
    Tendsto (fun n : ℕ => dipoleLagWindow n t) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t|
  simpa [dipoleLagWindow, div_eq_mul_inv] using
    (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
end Coelestis.Spectroscopy
