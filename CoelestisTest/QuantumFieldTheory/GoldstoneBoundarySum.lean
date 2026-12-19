import Coelestis.QuantumFieldTheory.GoldstoneBoundarySum

/-! # QF-11 · Two-level boundary charge witness -/

open Coelestis.QuantumFieldTheory
open scoped ComplexConjugate

private def energy : Fin 2 → ℝ := ![0, 1]
private def charge : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def ham : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => (energy i : ℂ))

example : (goldstoneDoubleComm charge ham 0 0).re = 2 := by
  norm_num [goldstoneDoubleComm, charge, ham, energy, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.sub_re]

example : 2 * (∑ i, energy i * ‖charge i 0‖ ^ 2) ≤ 2 := by
  have h := goldstone_boundary_charge_moment energy 0 rfl charge
    (by intro i; fin_cases i <;> simp [charge])
    ({()} : Finset Unit) ({()} : Finset Unit) (fun _ => ham) 2
    (by simp [ham]) (by simp)
    (by
      intro x _ _
      exact le_of_eq (by
        norm_num [goldstoneDoubleComm, charge, ham, energy, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Complex.mul_re, Complex.sub_re]))
  simpa using h
