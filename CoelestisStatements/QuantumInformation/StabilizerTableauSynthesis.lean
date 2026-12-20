import CoelestisStatements.QuantumInformation.StabilizerSinglePauliReduction

/-!
# QI-125 · Finite stabilizer tableau synthesis

This is the restricted row-echelon version of Gottesman--Knill tableau
synthesis.  It assumes nonzero commuting rows, disjoint active supports, and
one supplied bounded-cost circuit per row.  General tableau reduction is not
claimed here.  Human route: Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

structure GkTableau (m n : ℕ) where
  gens : Fin m → ZMod 4 × (Fin n → Fin 4)
  pivots : Fin m → Fin n
  circuits : Fin m → List (GkGate n)
  active : Fin m → Finset (Fin n)
  nonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0
  pivot_mem : ∀ i, pivots i ∈ active i
  disjoint : ∀ i j, i ≠ j → Disjoint (active i) (active j)
  step : ∀ i,
    gkCircuitUpdate (circuits i) (gens i) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3)
  rawPreserve : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i
  support : ∀ i g, g ∈ circuits i → gkGateQubits g ⊆ active i
  cost : ∀ i, (circuits i).length ≤ 5 * n

theorem GkTableau.synthesize {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.synthesize_of_row_support {m n : ℕ} (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.pivots_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective T.pivots := by sorry

theorem GkTableau.generator_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by sorry

theorem GkTableau.synthesize_capacity_bound {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.synthesize_of_row_support_capacity_bound {m n : ℕ}
    (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry


theorem GkTableau.recursive_head_tail_length_assembly {m n : ℕ}
    (T : GkTableau m n) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ 5 * n + (m - 1) * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.recursive_head_tail_assembly_of_positive_rows {m n : ℕ}
    (T : GkTableau m n) (hm : 1 ≤ m) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem gk_canonical_stage_plan_synthesis
    {m n : ℕ}
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (target : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hend : ∀ i, stages n i = target i) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (stages 0 i) = target i := by
  sorry

theorem GkTableau.synthesize_of_canonical_stage_plan
    {m n : ℕ} (T : GkTableau m n)
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstart : ∀ i, stages 0 i = T.gens i)
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (hend : ∀ i, stages n i =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  sorry

theorem GkTableau.pivot_normal_forms_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) := by
  sorry

theorem GkTableau.synthesize_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ m * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  sorry

theorem GkTableau.synthesize_capacity_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  sorry

theorem GkTableau.synthesize_of_row_support_capacity_rows_injective {m n : ℕ}
    (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  sorry

theorem gk_canonical_stage_plan_synthesis_injective
    {m n : ℕ}
    (stages : ℕ → Fin m → ZMod 4 × (Fin n → Fin 4))
    (gates : ℕ → List (GkGate n))
    (hstep : ∀ k, k < n → ∀ i,
      gkCircuitUpdate (gates k) (stages k i) = stages (k + 1) i)
    (hcost : ∀ k, k < n → (gates k).length ≤ 5 * n)
    (target : Fin m → ZMod 4 × (Fin n → Fin 4))
    (hend : ∀ i, stages n i = target i)
    (hinj : Function.Injective target) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (stages 0 i) = target i) ∧
      Function.Injective (fun i => gkCircuitUpdate G (stages 0 i)) := by
  sorry

end Coelestis.QuantumInformation
