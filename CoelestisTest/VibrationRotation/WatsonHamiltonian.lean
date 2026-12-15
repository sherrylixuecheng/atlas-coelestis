import Coelestis.VibrationRotation.WatsonHamiltonian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A two-state matrix witness for VR-13 with a nonzero mixed term. -/

namespace CoelestisTest.VibrationRotation

open Coelestis.VibrationRotation
open scoped Matrix

private def μ (a b : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 ∧ b = 0 then !![1, 0; 0, 2] else 0

private def J (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![0, 1; 1, 0] else 0

private def π (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![1, 0; 0, 0] else 0

-- All hypotheses hold jointly on explicit matrices, with nonzero angular momenta.
example : (watsonHamiltonian μ J π 0).IsHermitian := by
  apply watsonHamiltonian_isHermitian
  · intro a b
    fin_cases a <;> fin_cases b <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [μ]
  · intro a
    change (J a)ᴴ = J a
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [J]
  · intro a
    change (π a)ᴴ = π a
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [π]
  · exact Matrix.isHermitian_zero

example : watsonCoriolis μ J π = !![0, -(1 / 2 : ℂ); -(1 / 2 : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [watsonCoriolis, watsonContraction, μ, J, π, Fin.sum_univ_succ,
      Matrix.mul_apply, Matrix.smul_apply]

example : watsonHamiltonian μ J π 0 = !![11 / 8, -(1 / 2 : ℂ); -(1 / 2 : ℂ), 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [watsonHamiltonian, watsonPseudopotential, watsonContraction, μ, J, π,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.smul_apply]

end CoelestisTest.VibrationRotation
