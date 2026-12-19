import Coelestis.QuantumFieldTheory.GhostResponseDeterminant
open Coelestis.QuantumFieldTheory

-- Reversing the two ghost rows reverses orientation.
example : ghostTop 2 (exteriorPower.ιMulti ℝ 2
    (fun i j => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j)) = -1 := by
  rw [ghost_response_determinant _ _ (ghostTop_normalized 2)]
  norm_num [Matrix.det_fin_two]

-- A repeated row kills the top coefficient.
example : ghostTop 2 (exteriorPower.ιMulti ℝ 2
    (fun i j => (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j)) = 0 := by
  rw [ghost_response_determinant _ _ (ghostTop_normalized 2)]
  norm_num [Matrix.det_fin_two]
