import Coelestis.ManyBody.FermionicSingularSectors

/-! MB-19 · One fully occupied mode and one empty mode in a common diagonal basis. -/

open Matrix Coelestis.ManyBody

private def normalWeights : Fin 2 → ℝ := ![0, 1]

private def anomalousBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

example :
    (∀ i j, normalWeights i ≠ normalWeights j → anomalousBlock i j = 0) ∧
    (∀ i j, normalWeights i = normalWeights j → 0 < normalWeights i →
      anomalousBlock j i = -anomalousBlock i j) ∧
    anomalousBlockᴴ * anomalousBlock = anomalousBlock * anomalousBlockᴴ := by
  apply fermionic_pairing_diagonal_sectors
  · intro i
    fin_cases i <;> simp [normalWeights]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normalWeights, anomalousBlock, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal, Matrix.conjTranspose_apply, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normalWeights, anomalousBlock, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal, Matrix.transpose_apply]

example : anomalousBlock 0 0 = 1 ∧ anomalousBlock 0 1 = 0 ∧ anomalousBlock 1 1 = 0 := by
  norm_num [anomalousBlock, Matrix.diagonal]
