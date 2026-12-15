import Coelestis.Response.Rosenfeld
import Mathlib.LinearAlgebra.Matrix.Notation

/-! RS-14: one excited level at gap 2 with a positive unit rotatory strength at probe frequency 1. -/

namespace Coelestis.Response

private noncomputable def electricDipole (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![0, 1; 1, 0] else 0

private noncomputable def magneticDipole (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![0, -Complex.I; Complex.I, 0] else 0

private noncomputable def energy : Fin 2 → ℝ := ![0, 2]

private theorem electricHermitian (a : Fin 3) : (electricDipole a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> by_cases ha : a = 0 <;>
    simp [electricDipole, ha, Matrix.conjTranspose_apply]

private theorem magneticHermitian (a : Fin 3) : (magneticDipole a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> by_cases ha : a = 0 <;>
    simp [magneticDipole, ha, Matrix.conjTranspose_apply, Complex.star_def]

private theorem offResonance (n : Fin 2) (hn : n ≠ 0) : (energy n - energy 0) ^ 2 ≠ 1 ^ 2 := by
  fin_cases n
  · exact (hn rfl).elim
  · norm_num [energy]

example : rotatoryStrength electricDipole magneticDipole 0 1 = 1 := by
  norm_num [rotatoryStrength, electricDipole, magneticDipole, Fin.sum_univ_three]

example : (1 / 2 : ℝ) * (mixedDipoleResponseTrace energy electricDipole magneticDipole 0 1).im =
    (1 / 3 : ℝ) := by
  rw [rosenfeld_rotation_eq_sum _ _ _ _ _ electricHermitian magneticHermitian offResonance]
  have hexcited : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [hexcited, Finset.sum_singleton]
  norm_num [rotatoryStrength, energy, electricDipole, magneticDipole, Fin.sum_univ_three]

end Coelestis.Response
