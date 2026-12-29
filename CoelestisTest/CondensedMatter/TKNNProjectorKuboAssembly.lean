import Coelestis.CondensedMatter.TKNNProjectorKuboAssembly
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Coelestis.CondensedMatter
open scoped Matrix

namespace CoelestisTest.CondensedMatter

private def occ : Finset (Fin 3) := {0, 1}

private def energy : Fin 3 → ℝ := ![0, 0, 1]

private noncomputable def F (μ : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  if μ = 0 then !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  else !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]

private noncomputable def D (μ : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ := -F μ

/-- The occupied doublet has equal energies, while its gap to the empty
state is one. The two complex tangents satisfy the linearized constraints. -/
private theorem projectorFormula : tknnInterbandHallIntegrand energy occ F =
    Complex.I * Matrix.trace
    (tknnOccupationProjector occ * (D 0 * D 1 - D 1 * D 0)) := by
  apply tknnInterbandHallIntegrand_eq_occupationProjectorTrace
  · intro n hn m hm
    fin_cases n <;> fin_cases m <;> norm_num [occ, energy] at *
  · intro μ
    ext i j
    simp only [Matrix.add_apply, tknnOccupationProjector, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [occ, F, D]
  · intro μ
    dsimp
    ext i j
    simp only [Matrix.sub_apply, tknnOccupationProjector, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [occ, energy, F, D]

/-- The chosen orientation gives trace `2i` and Hall integrand `-2`. -/
example : tknnInterbandHallIntegrand energy occ F = -2 := by
  rw [projectorFormula]
  simp [occ, D, F, tknnOccupationProjector, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  linear_combination (2 : ℂ) * Complex.I_mul_I

end CoelestisTest.CondensedMatter
