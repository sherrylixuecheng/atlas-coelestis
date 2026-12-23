import Coelestis.Electromagnetism.KirchhoffObliquityError

/-! Known-answer checks for `KirchhoffObliquityError`. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

example (x : ScreenPlane) :
    kirchhoffGreenNormalDeriv 2 1 x x = kirchhoffParaxialNormal 2 1 x x := by
  have h := kirchhoff_paraxial_normal_error 2 1 x x (by norm_num)
  norm_num at h
  exact sub_eq_zero.mp h

/-- Off-axis witness: unit transverse offset `‖x − r‖ = 1`, `k = z = 1`. Then `s = 1`, the
amplitude term is `1/2`, the phase term `1/8`, and the kernel bound evaluates to `11/4`. -/
example :
    ‖kirchhoffGreenNormalDeriv 1 1 (EuclideanSpace.single 0 1) 0 -
        kirchhoffParaxialNormal 1 1 (EuclideanSpace.single 0 1) 0‖ ≤ 11 / 4 := by
  have h := kirchhoff_paraxial_normal_error 1 1 (EuclideanSpace.single 0 1) 0 one_pos
  have hn : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ScreenPlane) - 0‖ = 1 := by simp
  simp only [hn] at h
  norm_num at h
  linarith

/-- The obliquity-power bound with a non-zero displacement `s = 1`, `n = 2`, `k = z = 1`:
the error is at most `2 · 1/2 + 1/8 = 9/8`. -/
example :
    ‖((1 / Real.sqrt (1 ^ 2 + 1) : ℝ) : ℂ) ^ 2 * diffractionPhase (1 * Real.sqrt (1 ^ 2 + 1)) -
        diffractionPhase (1 * (1 + 1 / (2 * 1)))‖ ≤ 9 / 8 := by
  refine (paraxial_obliquity_power_error 1 1 1 2 one_pos zero_le_one).trans_eq ?_
  norm_num

end Coelestis.Electromagnetism
