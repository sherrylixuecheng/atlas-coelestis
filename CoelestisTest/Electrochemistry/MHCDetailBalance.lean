import Coelestis.Electrochemistry.MHCDetailBalance
import Mathlib.Tactic.NormNum

/-! # Marcus–Hush–Chidsey checks
Unit reorganisation energy and opposite nonzero biases meet the hypotheses. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real

example : mhcRate 1 1 2 = exp 2 * mhcRate 1 1 (-2) :=
  mhc_detailed_balance 1 (by norm_num) 2

example : mhcRate 1 1 0 =
    ∫ x : ℝ, exp (-(x - 1) ^ 2 / 4) / (1 + exp x) := by
  simp [mhcRate]

end CoelestisTest.Electrochemistry
