import Coelestis.QuantumFoundations.HVZCenterOfMass
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # QM-14: three unequal masses in two clusters. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations Finset

private def mass : Fin 3 → ℝ := ![1, 2, 3]
private def momentum : Fin 3 → ℝ := ![1, 0, 2]
private def cluster : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem mass_pos (i : Fin 3) : 0 < mass i := by
  fin_cases i <;> norm_num [mass]

private theorem cluster_surjective : Function.Surjective cluster := by
  intro k
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

example := partition_kinetic_split cluster cluster_surjective mass momentum mass_pos

/-- Known value: `1/2 + 0 + 4/6 = 7/6`. -/
example : ∑ i, momentum i ^ 2 / (2 * mass i) = 7 / 6 := by
  norm_num [momentum, mass, Fin.sum_univ_three]

/-- The total part is `9/12`, and the remainder is `5/12`. -/
example : (∑ i, momentum i) ^ 2 / (2 * ∑ i, mass i) = 3 / 4 := by
  norm_num [momentum, mass, Fin.sum_univ_three]

end CoelestisTest.QuantumFoundations
