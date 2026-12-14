import Coelestis.Embedding.BootstrapEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for EM-06 · Bootstrap embedding

Two fragments both contain the same two spin orbitals and exchange their edge and center labels.
Each has two admissible one-electron configurations, distinguished by whether its center is
occupied. The explicit matching potentials change the bare minimizers. The dressed minima
agree on both overlaps and give one electron when counting only the centers.
-/

namespace Coelestis.Embedding.BootstrapTest

private noncomputable def occupation (x : Bool) : ℝ := if x then 1 else 0
private noncomputable def population (_ : Bool) (x : Bool) : ℝ := occupation x
private noncomputable def edge (_ : Bool) (_ : Unit) (x : Bool) : ℝ := 1 - occupation x
private def neighbor (f : Bool) (_ : Unit) : Bool := !f
private noncomputable def center (_ : Bool) (_ : Unit) (x : Bool) : ℝ := occupation x
private noncomputable def energy (f x : Bool) : ℝ := if f = x then 0 else 2
private noncomputable def weights (f : Bool) (_ : Unit) : ℝ := if f then -3 else 3
private def candidate (f : Bool) : Bool := !f

/-- Known answers: the respective dressed energies are (5/2) and (-1); after subtracting
the frozen target and number terms, the matching Lagrangian equals the sum of bare energies. -/
example :
    bootstrapDressedEnergy energy edge population weights (1 / 2) false (candidate false) = 5 / 2 ∧
    bootstrapDressedEnergy energy edge population weights (1 / 2) true (candidate true) = -1 ∧
    bootstrapLagrangian energy edge population neighbor center 1
      candidate candidate weights (1 / 2) = 4 := by
  norm_num [bootstrapDressedEnergy, bootstrapLagrangian, energy, edge, population, occupation,
    center, neighbor, weights, candidate, Fintype.sum_bool]

/-- Non-vacuity: both fragments solve the dressed problems with nonzero edge potentials, the
two overlap equations hold, and their centers have one electron in total. -/
example :
    (∀ X, bootstrapLagrangian energy edge population neighbor center 1
        candidate candidate weights (1 / 2) ≤
      bootstrapLagrangian energy edge population neighbor center 1 candidate X weights (1 / 2)) ∧
    (∀ u v, bootstrapLagrangian energy edge population neighbor center 1 candidate candidate u v ≤
      bootstrapLagrangian energy edge population neighbor center 1
        candidate candidate weights (1 / 2)) := by
  apply (bootstrap_embedding_saddle_iff energy edge population neighbor center 1
    candidate weights (1 / 2)).2
  refine ⟨?_, ?_, ?_⟩
  · intro f x
    cases f <;> cases x <;>
      norm_num [bootstrapDressedEnergy, energy, edge, population, occupation, weights, candidate]
  · intro f a
    cases f <;> norm_num [edge, center, occupation, candidate, neighbor]
  · norm_num [candidate, population, occupation, Fintype.sum_bool]

end Coelestis.Embedding.BootstrapTest
