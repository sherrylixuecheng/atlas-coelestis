import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering

/-! QA-11 · Zero flux gives zero scattering and half flux gives nonzero
scattering in the backward direction. -/
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum

example (z : ℂ) : abAbelAmplitude 0 z = 0 := by
  simp [abAbelAmplitude]

example : ‖abAbelAmplitude (1 / 2) (-1)‖ ^ 2 = 1 := by
  rw [ab_abel_amplitude_modulus _ (by simp)]
  rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num [← Complex.ofReal_sub, Complex.norm_real]

end Coelestis.AdvancedQuantum
