import Coelestis.Correlation.SingleExcitationCC
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # A nonzero two-level excitation squares to zero. -/
namespace CoelestisTest.Correlation

open Coelestis.Correlation Matrix FQChem.VariationalMethods

private def T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

private theorem hT : T ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

example (H : Matrix (Fin 2) (Fin 2) ℂ) :
    transformed H T = H + H * T - T * H - T * H * T :=
  cc_single_excitation_transform H T hT

example : T 1 0 = 1 := by simp [T]

end CoelestisTest.Correlation
