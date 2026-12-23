import Coelestis.ChemicalGraph.CoulsonRushbrooke

/-! Ethylene realizes the alternant assumptions and has the paired energies ±1. -/
namespace CoelestisTest.ChemicalGraph

open ComparatorChallenges.CoulsonRushbrooke Matrix

example : ModelAssumptions ethylene := ethylene_modelAssumptions

example :
    ∃ v : Fin 1 ⊕ Fin 1 → ℝ, v ≠ 0 ∧ adjacency ethylene *ᵥ v = (-1 : ℝ) • v :=
  ((Coelestis.ChemicalGraph.coulsonRushbrooke 1 1 ethylene ethylene_modelAssumptions).2 1).mp
    ethylene_eigenvectors.1

end CoelestisTest.ChemicalGraph

/-! Allyl-type alternant graph (p = 1, q = 2) with bond orders 3 and 4: the eigenvector
(5; 3, 4) at energy 5 is mirrored at -5, and p + q = 3 makes the characteristic polynomial odd. -/
namespace CRTest
open ComparatorChallenges.CoulsonRushbrooke Matrix

private def allyl : Matrix (Fin 1) (Fin 2) ℝ := !![3, 4]

private theorem allyl_assumptions : ModelAssumptions allyl :=
  ⟨fun a b => by fin_cases a; fin_cases b <;> norm_num [allyl]⟩

private def allylUp : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ => 5) ![3, 4]

private theorem allylUp_eigen : adjacency allyl *ᵥ allylUp = (5 : ℝ) • allylUp := by
  ext (i | i)
  · fin_cases i
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, adjacency, allyl, allylUp]
    norm_num
  · fin_cases i <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, adjacency, allyl, allylUp] <;> ring

example : ∃ w : Fin 1 ⊕ Fin 2 → ℝ, w ≠ 0 ∧ adjacency allyl *ᵥ w = (-5 : ℝ) • w :=
  ((Coelestis.ChemicalGraph.coulsonRushbrooke 1 2 allyl allyl_assumptions).2 5).mp
    ⟨allylUp, fun h => by simpa [allylUp] using congrFun h (Sum.inl 0), allylUp_eigen⟩

example : (adjacency allyl).charpoly.eval (-2) = -(adjacency allyl).charpoly.eval 2 := by
  have h := (Coelestis.ChemicalGraph.coulsonRushbrooke 1 2 allyl allyl_assumptions).1 2
  rw [h]; norm_num

end CRTest
