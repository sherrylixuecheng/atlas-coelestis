import Coelestis.CriticalPhenomena.HarrisFiniteEnclosures

namespace Coelestis.CriticalPhenomena

open SimpleGraph MeasureTheory ProbabilityTheory Combinatorics.Grid
open scoped ENNReal

/-- The measurable-event criterion has a witness on a finite graph, even at density one half. -/
example : (⊤ : SimpleGraph Bool).bondTheta ⟨1 / 2, by norm_num⟩ false = 0 := by
  let G : SimpleGraph Bool := ⊤
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let B : ℕ → Set G.edgeSet := fun _ ↦ ∅
  let A : ℕ → Set (G.edgeSet → Bool) := fun _ ↦ Set.univ
  have hind : iIndepSet A (G.bondMeasure p) :=
    iIndepSet_bondMeasure_of_disjoint_blocks G p B A (fun _ _ _ ↦ by simp [B])
      (fun _ ↦ MeasurableSet.univ)
  exact bondTheta_eq_zero_of_independent_enclosures G p false A (fun _ ↦ MeasurableSet.univ)
    hind (ε := 1) one_ne_zero (by simp [A]) (fun _ _ _ ↦ Set.toFinite _)

/-- The singleton origin is an enclosure when all bonds are closed. -/
example : (gridGraphZ2.bondCluster (fun _ ↦ false) (0, 0)).Finite :=
  square_bondCluster_finite_of_closed_boundary
    (Set.finite_singleton ((0 : ℤ), (0 : ℤ))) (Set.mem_singleton _) (fun _ _ ↦ rfl)

end Coelestis.CriticalPhenomena
