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
