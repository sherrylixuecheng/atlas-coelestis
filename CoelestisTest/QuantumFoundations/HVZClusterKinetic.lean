import Coelestis.QuantumFoundations.HVZClusterKinetic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! # Unequal masses with vanishing total momentum. -/
namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations

example : (1 : ℝ) ^ 2 / 2 + (-1 : ℝ) ^ 2 / 4 = 3 / 4 := by
  have h := hvz_two_cluster_kinetic_split (ι := Fin 1) (mA := 1) (mB := 2)
    (by norm_num) (by norm_num) (fun _ ↦ 1) (fun _ ↦ -1)
  norm_num [Fin.sum_univ_one] at h ⊢

end CoelestisTest.QuantumFoundations
