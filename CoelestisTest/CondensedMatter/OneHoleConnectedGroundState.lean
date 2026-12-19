import Coelestis.CondensedMatter.OneHoleConnectedGroundState
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

open Coelestis.CondensedMatter
open scoped BigOperators

example (r : Fin 2 → ℝ) (heq : 2 * (r 0 ^ 2 + r 1 ^ 2) = (r 0 + r 1) ^ 2) :
    r 0 = r 1 := by
  have hequal : (2 : ℝ) * (∑ i : Fin 2, (1 * r i) ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, 1 * (1 * r i) * (1 * r j) := by
    simp only [Fin.sum_univ_two, one_mul]
    linear_combination heq
  obtain ⟨c, hc⟩ := oneHole_connected_ground_state_unique
    (fun _ _ : Fin 2 => 1) (fun _ => 1) 2 (by simp)
    (by simp) (by simp) (by simp [Fin.sum_univ_two])
    (fun _ _ => Relation.ReflTransGen.single (by norm_num)) r hequal
  exact (hc 0).trans (hc 1).symm
