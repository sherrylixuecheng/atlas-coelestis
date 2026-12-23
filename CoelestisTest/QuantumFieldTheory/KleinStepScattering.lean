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
private lemma matches_example : Matches (1 / 2) 2 (-3 / 5) (2 / 5) := by
  norm_num [Matches]

-- The channel theorem at m = 3, E = 5, V = 10 (supercritical: 5 + 3 < 10).
example : ∃ p q a b : ℝ, 0 < p ∧ q < 0 ∧ (5 : ℝ) - 10 < -3 ∧ 0 < a ∧ 0 < b ∧
    OnShell 3 5 p a ∧ OnShell 3 5 (-p) (-a) ∧ OnShell 3 (5 - 10) q b :=
  klein_step_onShell_channels 3 5 10 (by norm_num) (by norm_num) (by norm_num)

-- Matching determines the amplitudes: r = (a − b)/(a + b) = −3/5 for a = 1/2, b = 2.
example : (-3 / 5 : ℂ) = (((1 / 2 - 2) / (1 / 2 + 2) : ℝ) : ℂ) :=
  ((klein_step_matches_iff (1 / 2) 2 (by norm_num) (by norm_num) _ _).1 matches_example).1

-- Flux conservation through the theorem: R + T = 1 with T > 0.
example :
    -current (-3 / 5) (-((1 / 2 : ℝ) : ℂ) * (-3 / 5)) / current 1 ((1 / 2 : ℝ) : ℂ) +
        current (2 / 5) (((2 : ℝ) : ℂ) * (2 / 5)) / current 1 ((1 / 2 : ℝ) : ℂ) = 1 ∧
    0 < current (2 / 5) (((2 : ℝ) : ℂ) * (2 / 5)) / current 1 ((1 / 2 : ℝ) : ℂ) :=
  let h := klein_step_flux (1 / 2) 2 (by norm_num) (by norm_num) _ _ matches_example
  ⟨h.2.2.1, h.2.2.2⟩

-- The reflected flux is negative and the transmitted flux is positive.
example :
    -current (-3 / 5) (3 / 10) / current 1 (1 / 2) = 9 / 25 ∧
    current (2 / 5) (4 / 5) / current 1 (1 / 2) = 16 / 25 := by
  norm_num [current, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

end CoelestisTest.QuantumFieldTheory
