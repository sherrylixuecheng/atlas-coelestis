import Coelestis.QuantumFieldTheory.KleinStepScattering
import Mathlib.Tactic.NormNum

/-! Exact witness and flux checks for the one-dimensional Klein step (QF-28). -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory KleinStep

-- For m = 3, E = 5, V = 10 the three modes have momenta 4, -4 and -4.
example : (0 : ℝ) < 3 ∧ (3 : ℝ) < 5 ∧ (5 : ℝ) + 3 < 10 ∧
    OnShell 3 5 4 (1 / 2) ∧ OnShell 3 5 (-4) (-1 / 2) ∧ OnShell 3 (-5) (-4) 2 := by
  norm_num [OnShell]

-- Upper and lower spinor components agree at the interface.
example : Matches (1 / 2) 2 (-3 / 5) (2 / 5) := by
  norm_num [Matches]

-- The reflected flux is negative and the transmitted flux is positive.
example :
    -current (-3 / 5) (3 / 10) / current 1 (1 / 2) = 9 / 25 ∧
    current (2 / 5) (4 / 5) / current 1 (1 / 2) = 16 / 25 := by
  norm_num [current, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

end CoelestisTest.QuantumFieldTheory
