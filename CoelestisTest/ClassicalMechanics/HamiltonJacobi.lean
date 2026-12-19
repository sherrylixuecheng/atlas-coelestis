import Coelestis.ClassicalMechanics.HamiltonJacobi

/-! # CM-08 · A one-dimensional free-particle trajectory -/

namespace Coelestis.ClassicalMechanics.HamiltonJacobiTest

open Matrix

example : IsCompleteIntegral (freeH 2) (freeS (n := 1) 2) :=
  freeS_isCompleteIntegral (by norm_num)

example : freeH 2 (![0] : Fin 1 → ℝ) ![2] 0 = 1 := by
  norm_num [freeH, dotProduct, Fin.sum_univ_one]

example : HasDerivAt (fun s : ℝ => (![3] : Fin 1 → ℝ) + (s / 2) • ![2]) ![1] 0 := by
  have h := (free_jacobi_straight_line (m := 2) (by norm_num)
    (![2] : Fin 1 → ℝ) ![3] 0).1
  convert h using 1
  ext i
  fin_cases i
  norm_num [Pi.smul_apply]

example : HasDerivAt (fun s : ℝ => freeS 2 ((![3] : Fin 1 → ℝ) + (s / 2) • ![2]) ![2] s) 1 0 := by
  simpa [dotProduct, Fin.sum_univ_one] using
    (free_action_rate (m := 2) (by norm_num) (![2] : Fin 1 → ℝ) ![3] 0)

end Coelestis.ClassicalMechanics.HamiltonJacobiTest
