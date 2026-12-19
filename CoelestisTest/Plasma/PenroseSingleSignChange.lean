import Coelestis.Plasma.PenroseSingleSignChange

/-! The zero profile has no growing root at positive wave number. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

example : ¬ ∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse (fun _ => 0) z = 1 := by
  have h := penrose_single_sign_change_criterion (fun _ => 0) (by simp) 1
    (Eventually.of_forall (by intro v; simp)) 1 zero_lt_one
  intro hRoot
  have hImpossible := h.mp (by simpa only [Complex.ofReal_one, one_pow] using hRoot)
  norm_num at hImpossible

example (s : ℝ) (hs : 0 < s) :
    penroseSymmetricResponse (fun _ => 0) (Complex.I * (s : ℂ)) = 0 := by
  rw [penrose_symmetric_response_on_axis _ _ hs]
  simp [penroseImaginaryResponse]

end CoelestisTest.Plasma
