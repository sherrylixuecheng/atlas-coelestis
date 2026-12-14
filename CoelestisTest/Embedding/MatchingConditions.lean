import Coelestis.Embedding.MatchingConditions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for EM-05 · Matching conditions

A one-orbital fragment is empty at chemical potential zero and occupied at chemical potential
two when adding one electron costs one unit of energy. A pair of one-orbital fragments with the
electron assigned to opposite fragments in the two descriptions has the same total population
and a squared fitting cost of two.
-/

namespace Coelestis.Embedding.MatchingConditionsTest

/-- Empty and occupied one-orbital states have energies zero and one. -/
private def energy (_ : Unit) (occupied : Bool) : ℝ := if occupied then 1 else 0

private def density (_ : Unit) (occupied : Bool) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ => if occupied then 1 else 0

/-- Non-vacuity: the two selected minimizers have different populations. -/
example :
    (∑ a : Unit, dmetFragmentPopulation id a (density a false)) ≤
      ∑ a : Unit, dmetFragmentPopulation id a (density a true) := by
  apply dmet_total_population_le_of_chemicalPotential_lt id energy density
    (fun _ => false) (fun _ => true) (μ := 0) (ν := 2)
  · norm_num
  · intro a z
    cases a
    cases z <;> norm_num [energy, density, dmetFragmentPopulation]
  · intro a z
    cases a
    cases z <;> norm_num [energy, density, dmetFragmentPopulation]

private def target : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
private def reference : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

/-- Known answer: equal total charge can coexist with different fragment charges. -/
example : (∑ a : Fin 2, dmetFragmentPopulation id a target) = reference.trace.re ∧
    dmetFragmentFitCost id (fun _ => target) reference = 2 := by
  constructor
  · simp [dmetFragmentPopulation, target, reference, Finset.sum_filter, Matrix.trace, Fin.sum_univ_two]
  · norm_num [dmetFragmentFitCost, target, reference, Finset.sum_filter, Fin.sum_univ_two, Complex.normSq_apply]

end Coelestis.Embedding.MatchingConditionsTest
