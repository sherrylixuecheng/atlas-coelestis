import Coelestis.VibrationRotation.MorseLowering

/-! VR-04 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

/-- Non-vacuity: the ground profile is annihilated. -/
example (α β x : ℝ) : morseLower α β (morseLevel β 0 α) x = 0 :=
  (morse_lower_eq_zero_iff α β _ (morse_level_differentiable β α 0).1).mpr
    ⟨1, fun y => (one_mul _).symm⟩ x

/-- Known answer: lowering then raising level one multiplies it by `α² - (α - 1)²`. -/
example (α β x : ℝ) : morseRaise α β (morseLower α β (morseLevel β 1 α)) x =
    (α ^ 2 - (α - 1) ^ 2) * morseLevel β 1 α x := by
  have hLevel := morse_level_differentiable β α 1
  have h := morse_raise_lower α β (-(α - 1) ^ 2) (morseLevel β 1 α) hLevel.1 hLevel.2
    (fun y => by
      have hy := morse_level_eigen β α 1 y
      push_cast at hy
      exact hy) x
  rw [h]
  ring

end Coelestis.VibrationRotation
