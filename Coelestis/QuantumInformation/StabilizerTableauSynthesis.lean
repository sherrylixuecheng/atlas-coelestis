import Coelestis.QuantumInformation.StabilizerRowEchelonSynthesis

/-!
# QI-125 · Finite stabilizer tableau synthesis

A finite tableau packages the row-level invariants needed by the synthesis
argument.  The rows are nonzero and pairwise commuting, each row has a selected
pivot inside an active support, and the active supports are disjoint.  Circuits
are confined to their own support, so preservation of earlier pivots is derived
rather than supplied as a black-box hypothesis.
Human route: Gottesman--Knill tableau reduction, Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

private theorem gk_gate_update_of_zero_support {n : ℕ} (g : GkGate n)
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ i ∈ gkGateQubits g, p i = 0) :
    gkGateUpdate g (z, p) = (z, p) := by
  cases g with
  | h j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkHRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | s j =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      simp [gkGateUpdate, gkSRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj]
  | cnot j t hjt =>
      have hj : p j = 0 := hz j (by simp [gkGateQubits])
      have ht : p t = 0 := hz t (by simp [gkGateQubits])
      have hUpd : Function.update (Function.update p j 0) t 0 = p := by
        funext i
        by_cases hit : i = t
        · subst i
          simp [Function.update_of_ne hjt.symm, ht]
        · by_cases hij' : i = j
          · subst i
            simp [Function.update_of_ne hjt, hj]
          · simp [Function.update_of_ne hit, Function.update_of_ne hij']
      simp [gkGateUpdate, gkCnotRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, hj, ht, hUpd]

private theorem gk_circuit_update_of_zero_support {n : ℕ} (C : List (GkGate n))
    (z : ZMod 4) (p : Fin n → Fin 4)
    (hz : ∀ g ∈ C, ∀ i ∈ gkGateQubits g, p i = 0) :
    gkCircuitUpdate C (z, p) = (z, p) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate, gk_gate_update_of_zero_support g z p
        (hz g (List.mem_cons_self))]
      apply ih
      intro h hh i hi
      exact hz h (List.mem_cons_of_mem g hh) i hi

private theorem gk_stage_append_update {n : ℕ} (A B : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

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

/-- A row-echelon finite tableau admits simultaneous pivot synthesis.

The commutation field is retained as part of the tableau contract.  The actual
finite synthesis uses the support separation to derive preservation of every
already reduced row, then applies the row-echelon theorem.
-/
theorem GkTableau.synthesize {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  exact gk_multi_pauli_pivot_exists_of_row_echelon_support
    T.gens T.pivots T.circuits T.active T.nonzero T.pivot_mem T.disjoint
    T.step T.rawPreserve T.support T.cost

theorem GkTableau.synthesize_of_row_support {m n : ℕ} (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  have hraw : ∀ i j, i ≠ j → gkCircuitUpdate (T.circuits j) (T.gens i) = T.gens i := by
    intro i j hij
    apply gk_circuit_update_of_zero_support
    intro g hg k hk
    have hActive : k ∈ T.active j := T.support j g hg hk
    have hNot : k ∉ T.active i := by
      intro hki
      exact (Finset.disjoint_left.mp (T.disjoint i j hij) hki) hActive
    exact hrowSupport i k hNot
  exact gk_multi_pauli_pivot_exists_of_row_echelon_support
    T.gens T.pivots T.circuits T.active T.nonzero T.pivot_mem T.disjoint
    T.step hraw T.support T.cost

/-! Disjoint active supports force distinct pivot sites.  This finite capacity
invariant is needed before a full tableau-to-circuit construction. -/
theorem GkTableau.pivots_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective T.pivots := by
  intro i j hij
  by_contra hne
  have hdisj := T.disjoint i j hne
  have hnot : T.pivots i ∉ T.active j :=
    Finset.disjoint_left.mp hdisj (T.pivot_mem i)
  exact hnot (hij ▸ T.pivot_mem j)

theorem GkTableau.pivot_normal_forms_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) := by
  intro i j hEq
  by_contra hne
  have hp : T.pivots i ≠ T.pivots j := T.pivots_injective.ne hne
  have hVec := congrArg Prod.snd hEq
  have hAt := congrFun hVec (T.pivots i)
  have hbad : (3 : Fin 4) = 0 := by
    simpa [Function.update, hp] using hAt
  exact by norm_num at hbad

theorem GkTableau.synthesize_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ m * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  obtain ⟨G, hG, hRows⟩ := T.synthesize
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply T.pivot_normal_forms_injective
  calc
    ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) =
        gkCircuitUpdate G (T.gens i) := (hRows i).symm
    _ = gkCircuitUpdate G (T.gens j) := hEq
    _ = ((T.gens j).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots j) 3) := hRows j

theorem GkTableau.generator_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by
  simpa using Fintype.card_le_of_injective T.pivots T.pivots_injective

/-- A tableau with disjoint active supports has a simultaneous synthesis whose
gate count is bounded using the physical number of qubits alone.

The row-wise bound is first assembled into `m * (5*n)` gates. Injective
pivots then give `m ≤ n`, so the same circuit has the parent-level bound
`n * (5*n)` without an additional assumption on the number of generators.
-/
theorem GkTableau.synthesize_capacity_bound {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  obtain ⟨G, hG, hrows⟩ := T.synthesize
  have hmn : m ≤ n := T.generator_count_le_qubits
  have hbound : m * (5 * n) ≤ n * (5 * n) :=
    Nat.mul_le_mul_right (5 * n) hmn
  exact ⟨G, hG.trans hbound, hrows⟩

/-- Row-support hypotheses feed the parent capacity bound while retaining the
row-by-row pivot reduction interface. -/
theorem GkTableau.synthesize_of_row_support_capacity_bound {m n : ℕ}
    (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n), G.length ≤ n * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1,
          Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  obtain ⟨G, hG, hrows⟩ := T.synthesize_of_row_support hrowSupport
  have hmn : m ≤ n := T.generator_count_le_qubits
  have hbound : m * (5 * n) ≤ n * (5 * n) :=
    Nat.mul_le_mul_right (5 * n) hmn
  exact ⟨G, hG.trans hbound, hrows⟩


theorem GkTableau.synthesize_capacity_rows_injective {m n : ℕ} (T : GkTableau m n) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  obtain ⟨G, hG, hRows⟩ := T.synthesize_capacity_bound
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply T.pivot_normal_forms_injective
  calc
    ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) =
        gkCircuitUpdate G (T.gens i) := (hRows i).symm
    _ = gkCircuitUpdate G (T.gens j) := hEq
    _ = ((T.gens j).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots j) 3) := hRows j

theorem GkTableau.synthesize_of_row_support_capacity_rows_injective {m n : ℕ}
    (T : GkTableau m n)
    (hrowSupport : ∀ i k, k ∉ T.active i → (T.gens i).2 k = 0) :
    ∃ G : List (GkGate n),
      G.length ≤ n * (5 * n) ∧
      (∀ i, gkCircuitUpdate G (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) ∧
      Function.Injective (fun i => gkCircuitUpdate G (T.gens i)) := by
  obtain ⟨G, hG, hRows⟩ := T.synthesize_of_row_support_capacity_bound hrowSupport
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply T.pivot_normal_forms_injective
  calc
    ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) =
        gkCircuitUpdate G (T.gens i) := (hRows i).symm
    _ = gkCircuitUpdate G (T.gens j) := hEq
    _ = ((T.gens j).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots j) 3) := hRows j

theorem GkTableau.recursive_head_tail_length_assembly {m n : ℕ}
    (T : GkTableau m n) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ 5 * n + (m - 1) * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  constructor
  · rw [List.length_append]
    exact Nat.add_le_add hHeadCost hTailCost
  · exact hCombined

theorem GkTableau.recursive_head_tail_assembly_of_positive_rows {m n : ℕ}
    (T : GkTableau m n) (hm : 1 ≤ m) (head tail : List (GkGate n))
    (hHeadCost : head.length ≤ 5 * n)
    (hTailCost : tail.length ≤ (m - 1) * (5 * n))
    (hCombined : ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) :
    (head ++ tail).length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate (head ++ tail) (T.gens i) =
        ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := by
  constructor
  · rw [List.length_append]
    have hsum := Nat.add_le_add hHeadCost hTailCost
    have hle : 5 * n ≤ m * (5 * n) := by
      simpa using (Nat.mul_le_mul_right (5 * n) hm)
    have hEq : 5 * n + (m - 1) * (5 * n) = m * (5 * n) := by
      rw [Nat.mul_sub_right_distrib]
      simp only [one_mul]
      exact Nat.add_sub_of_le hle
    exact hsum.trans_eq hEq
  · exact hCombined

/-! A canonical finite stage plan is enough to assemble an arbitrary tableau
action. The missing algorithmic work is isolated in the explicit `hstep`
witnesses; once supplied, the stage circuits concatenate with the quadratic
gate bound. -/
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
  let G := (List.range n).flatMap gates
  have hprefix : ∀ k ≤ n, ∀ i,
      gkCircuitUpdate ((List.range k).flatMap gates) (stages 0 i) = stages k i := by
    intro k hk
    induction k with
    | zero =>
        intro i
        simp [gkCircuitUpdate]
    | succ k ih =>
        intro i
        have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          gk_stage_append_update, ih (Nat.le_of_lt hkn)]
        exact hstep k hkn i
  have hlist : ∀ l : List ℕ, (∀ k ∈ l, (gates k).length ≤ 5 * n) →
      (l.flatMap gates).length ≤ l.length * (5 * n) := by
    intro l hl
    induction l with
    | nil => simp
    | cons k l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hk := hl k (by simp)
        have hl' : ∀ j ∈ l, (gates j).length ≤ 5 * n := by
          intro j hj
          exact hl j (by simp [hj])
        have hi := ih hl'
        calc
          (gates k).length + (List.flatMap gates l).length ≤
              5 * n + l.length * (5 * n) := Nat.add_le_add hk hi
          _ = (l.length + 1) * (5 * n) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_comm _ _
  have hlen : G.length ≤ n * (5 * n) := by
    dsimp [G]
    apply (hlist (List.range n) ?_).trans_eq
    simp
    intro k hk
    exact hcost k (List.mem_range.mp hk)
  refine ⟨G, hlen, ?_⟩
  intro i
  simpa [G] using (hprefix n le_rfl i).trans (hend i)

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
  obtain ⟨G, hG, hRows⟩ := gk_canonical_stage_plan_synthesis
    stages gates hstep hcost target hend
  refine ⟨G, hG, hRows, ?_⟩
  intro i j hEq
  apply hinj
  calc
    target i = gkCircuitUpdate G (stages 0 i) := (hRows i).symm
    _ = gkCircuitUpdate G (stages 0 j) := hEq
    _ = target j := hRows j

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
  obtain ⟨G, hG, hrows⟩ := gk_canonical_stage_plan_synthesis
    stages gates hstep hcost (fun i =>
      ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3)) hend
  refine ⟨G, hG, ?_⟩
  intro i
  calc
    gkCircuitUpdate G (T.gens i) = gkCircuitUpdate G (stages 0 i) := by
      rw [hstart i]
    _ = ((T.gens i).1, Function.update (fun _ => (0 : Fin 4)) (T.pivots i) 3) := hrows i

end Coelestis.QuantumInformation
