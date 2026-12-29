import Coelestis.NuclearPhysics.BetheBlochBondCurrent

/-! Two configurations, a Hermitian hopping matrix and two orthonormal energy states. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics Matrix
open scoped Interval

private noncomputable def currentBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, 4 / 5; 4 / 5, -3 / 5]

private noncomputable def currentHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  !![16 / 25, -12 / 25; -12 / 25, 9 / 25]

private def currentEnergy (n : Fin 2) : ℝ := if n = 0 then 0 else 1

private def currentPosition (_ : Fin 1) (a : Fin 2) : ℝ := if a = 0 then 0 else 1

private theorem currentHamiltonian_hermitian : currentHamiltonian.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [currentHamiltonian, Matrix.conjTranspose_apply, Complex.star_def]

private theorem currentBasis_eigenbasis :
    currentHamiltonian * currentBasis =
      currentBasis * diagonal (fun j => (currentEnergy j : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [currentHamiltonian, currentBasis, currentEnergy, Matrix.mul_apply,
      Matrix.mul_diagonal, Fin.sum_univ_two] <;> ring

/-- The value at zero wave number is the hopping times i and the bond length. -/
example :
    betheBondCurrent currentHamiltonian currentPosition currentPosition 1 0 0 1 =
      (-12 / 25 : ℂ) * Complex.I := by
  norm_num [betheBondCurrent, betheBondPhase, currentHamiltonian, currentPosition,
    Fin.sum_univ_one, intervalIntegral.integral_const, Complex.real_smul] <;> ring

/-- The two-state microscopic current obeys transition continuity at nonzero wave number π. -/
example :
    Complex.I * (Real.pi : ℂ) *
      betheCoordinateTransition currentBasis
        (betheBondCurrent currentHamiltonian currentPosition currentPosition 1 Real.pi) 1 0 =
      Complex.I * betheCoordinateDensity currentBasis currentPosition 1 0 Real.pi := by
  simpa [currentEnergy] using bethe_bond_current_continuity currentBasis currentHamiltonian
    currentPosition currentEnergy 1 0 1 Real.pi currentHamiltonian_hermitian
    currentBasis_eigenbasis

/-- A strictly finite transverse interval with (Q_{min}=1), cutoff 2 and (b=1/4). -/
example :
    (∫ Q in (1 : ℝ)..2, (1 - 1 / Q) / (16 * (Q - 1 / 4) ^ 2)) =
      ∫ t in (1 / 2 : ℝ)..1, betheTransverseDipoleKernel (1 / 4) t := by
  have h := bethe_transverse_current_integral_eq 2 (1 / 2) 1 2 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro Q _
  change (1 - 1 / Q) / (16 * (Q - 1 / 4) ^ 2) = (1 - Q⁻¹) / 16 / (Q - 1 / 4) ^ 2
  rw [div_div, one_div]

end CoelestisTest.NuclearPhysics
