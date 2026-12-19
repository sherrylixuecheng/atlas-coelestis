import Coelestis.SoftMatter.HelfrichRevolutionGaussian

/-! # PS-20 · Unit-speed sphere meridian and cylinder -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter Set

example :
    (∫ s in (0 : ℝ)..Real.pi,
      (2 * Real.pi * 1) * (helfrichRevolutionGaussian Real.sin (fun s => -Real.cos s) s *
        Real.sin s)) = 4 * Real.pi * 1 := by
  have hZ : deriv (fun s => -Real.cos s) = Real.sin := by
    funext s
    simpa only [neg_neg] using ((Real.hasDerivAt_cos s).fun_neg).deriv
  have hR : deriv Real.sin = Real.cos := funext fun s => (Real.hasDerivAt_sin s).deriv
  apply helfrich_revolution_two_pole_energy
  · exact Real.pi_pos
  · exact fun s hs => Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  · rw [hR]
    exact Real.differentiable_cos
  · rw [hZ]
    exact Real.differentiable_sin
  · rw [hR, show deriv Real.cos = (fun s => -Real.sin s) from
      funext fun s => (Real.hasDerivAt_cos s).deriv]
    fun_prop
  · intro s hs
    rw [hR, hZ]
    nlinarith [Real.sin_sq_add_cos_sq s]
  · simp [hR]
  · simp [hR]

example : helfrichRevolutionGaussian (fun _ => 3) (fun s => s) 0 = 0 := by
  simp [helfrichRevolutionGaussian, deriv_const]

end CoelestisTest.SoftMatter
