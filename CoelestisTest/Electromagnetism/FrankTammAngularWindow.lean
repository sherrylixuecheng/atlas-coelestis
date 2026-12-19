import Coelestis.Electromagnetism.FrankTammAngularWindow

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.Electromagnetism

example : ∃ a w : ℝ, 0 < a ∧ 0 < w ∧ frankTammAngularWindow a w = 35 / 48 := by
  refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, ?_⟩
  rw [frankTamm_angular_window_interior _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Coelestis.Electromagnetism
