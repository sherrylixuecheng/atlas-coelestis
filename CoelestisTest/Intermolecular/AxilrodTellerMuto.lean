import Coelestis.Intermolecular.AxilrodTellerMuto

/-! # Tests for the Axilrod–Teller–Muto triple-dipole energy (IM-11) -/

open Coelestis.Intermolecular
open scoped Matrix

/-- A 3–4–5 triangle realizes all hypotheses and gives a positive angular factor of one. -/
example :
    atmCyclicEnergy (60 ^ 3) 3 4 5 ![1, 0, 0] ![0, 1, 0] ![-(3 / 5), -(4 / 5), 0] = 1 := by
  have hclose :
      (3 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ) + (4 : ℝ) • (![0, 1, 0] : Fin 3 → ℝ) +
        (5 : ℝ) • (![-(3 / 5), -(4 / 5), 0] : Fin 3 → ℝ) = 0 := by
    ext i
    fin_cases i <;> norm_num
  rw [atm_cyclicEnergy_eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three]) hclose]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- Three equally spaced collinear sites give the angular factor `-2`, evaluated
directly from the tensor definition. -/
example :
    atmCyclicEnergy 1 1 1 2 ![1, 0, 0] ![1, 0, 0] ![-1, 0, 0] = -(1 / 4) := by
  norm_num [atmCyclicEnergy, atmDipoleTensor, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
    Matrix.vecMulVec, Fin.sum_univ_three]
