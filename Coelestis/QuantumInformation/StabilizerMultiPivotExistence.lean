import Coelestis.QuantumInformation.StabilizerMultiPivotCostBound

/-!
# QI-125 · Multi-generator synthesis from row pivots

A parent-level existence theorem for the finite tableau model.  Every generator
is assumed nontrivial, so the single-row pivot theorem supplies a circuit and a
pivot.  If the supplied circuits preserve already reduced pivot rows, the
finite concatenation reduces all generators and has the linear gate bound.
The preservation condition is explicit because the general tableau algorithm
which constructs it is outside this finite model.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Simultaneous synthesis from the single-row pivot theorem, under explicit
    preservation of previously reduced rows. -/
theorem gk_multi_pauli_pivot_exists_of_preserve
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (Classical.choose (gk_single_pauli_pivot (gens j).2 (gens j).1
        (Classical.choose (hnonzero j)) (Classical.choose_spec (hnonzero j)))) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate ((Classical.choose (gk_single_pauli_pivot (gens j).2 (gens j).1 (Classical.choose (hnonzero j))
        (Classical.choose_spec (hnonzero j)))) : List (GkGate n))
        ((gens i).1, Function.update (fun _ => (0 : Fin 4))
          (Classical.choose (hnonzero i)) 3) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4))
        (Classical.choose (hnonzero i)) 3)) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4))
          (Classical.choose (hnonzero i)) 3) := by
  let pivots : Fin m → Fin n := fun i => Classical.choose (hnonzero i)
  let circuits : Fin m → List (GkGate n) := fun i =>
    Classical.choose (gk_single_pauli_pivot (gens i).2 (gens i).1
      (Classical.choose (hnonzero i)) (Classical.choose_spec (hnonzero i)))
  have hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
    intro i
    dsimp [circuits, pivots]
    have hs := (Classical.choose_spec (gk_single_pauli_pivot (gens i).2 (gens i).1
      (Classical.choose (hnonzero i)) (Classical.choose_spec (hnonzero i)))).2
    convert hs using 1
    congr 1
    funext j
    by_cases hj : j = Classical.choose (hnonzero i)
    · subst j
      simp
    · simp [Function.update, hj]
  have hcost : ∀ i, (circuits i).length ≤ 5 * n := by
    intro i
    simpa [circuits] using
      (Classical.choose_spec (gk_single_pauli_pivot (gens i).2 (gens i).1
        (Classical.choose (hnonzero i)) (Classical.choose_spec (hnonzero i)))).1
  have hp : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
    intro i j hij
    exact hpreserve i j hij
  have hraw' : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i := by
    intro i j hij
    exact hraw i j hij
  let G := (List.finRange m).flatMap circuits
  have ha := gk_multi_pauli_pivot_assembly gens pivots circuits hstep hraw' hp
  have hc := gk_multi_pauli_pivot_length_le gens pivots circuits hstep hraw' hp hcost
  refine ⟨G, hc, ?_⟩
  intro i
  exact (ha.1 i)

end Coelestis.QuantumInformation
