import Coelestis.Response.RosenfeldResonance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # RS-14: a resonant two-level system where the totalized formula is off by `1/4`. -/

set_option autoImplicit false

namespace CoelestisTest.Response

open Coelestis.Response

private noncomputable def electric (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![0, 1; 1, 0] else 0

private noncomputable def magnetic (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then !![0, -Complex.I; Complex.I, 0] else 0

private noncomputable def level : Fin 2 → ℝ := ![0, 1]

private theorem electric_isHermitian (a : Fin 3) : (electric a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> by_cases ha : a = 0 <;>
    simp [electric, ha, Matrix.conjTranspose_apply]

private theorem magnetic_isHermitian (a : Fin 3) : (magnetic a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> by_cases ha : a = 0 <;>
    simp [magnetic, ha, Matrix.conjTranspose_apply, Complex.star_def]

/-- At resonance the left side is `-1/4`, while every term of the sum over states is zero. -/
example : (1 / 2 : ℝ) * (mixedDipoleResponseTrace level electric magnetic 0 1).im = -(1 / 4) := by
  rw [rosenfeld_resonant_defect level electric magnetic 0 1 one_ne_zero electric_isHermitian
    magnetic_isHermitian]
  have hexcited : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [hexcited, Finset.sum_singleton]
  norm_num [rotatoryStrength, level, electric, magnetic, Fin.sum_univ_three]

example : ∑ n ∈ Finset.univ.erase (0 : Fin 2), (1 : ℝ) ^ 2 *
    rotatoryStrength electric magnetic 0 n / ((level n - level 0) ^ 2 - 1 ^ 2) = 0 := by
  have hexcited : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [hexcited, Finset.sum_singleton]
  norm_num [level]

end CoelestisTest.Response
