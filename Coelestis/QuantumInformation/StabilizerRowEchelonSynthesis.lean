import Coelestis.QuantumInformation.StabilizerDisjointSupportSynthesis

/-!
# QI-125 · Row-echelon support scheduling

A parent-level synthesis theorem for a tableau whose pivot rows have pairwise
separated active supports.  The support separation is stated at the row level,
while each row circuit is required only to stay inside its own active support.
This derives the gate-wise preservation condition used by the finite multi-pivot
assembly.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- A circuit leaves a coordinate unchanged when none of its gates touches it. -/
private theorem gkCircuitUpdate_apply_of_not_mem {n : ℕ} (C : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) (k : Fin n) (hC : ∀ g ∈ C, k ∉ gkGateQubits g) :
    (gkCircuitUpdate C x).2 k = x.2 k := by
  induction C generalizing x with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate, ih (gkGateUpdate g x) (fun h hh => hC h (List.mem_cons_of_mem g hh))]
      exact gkGateUpdate_apply_of_not_mem g x k (hC g List.mem_cons_self)

/-- A gate fixes a phased Pauli string that is the identity on the gate's qubits. -/
private theorem gkGateUpdate_eq_self_of_zero {n : ℕ} (g : GkGate n)
    (x : ZMod 4 × (Fin n → Fin 4)) (hx : ∀ q ∈ gkGateQubits g, x.2 q = 0) :
    gkGateUpdate g x = x := by
  obtain ⟨z, p⟩ := x
  cases g with
  | h j =>
      have hj : p j = 0 := hx j (by simp [gkGateQubits])
      have hR : gkHRule 0 = (false, 0) := by decide
      simp only [gkGateUpdate, hj, hR]
      refine Prod.ext (by simp [gkSignPhase]) ?_
      funext q
      by_cases hqj : q = j
      · subst hqj; simp [hj]
      · simp [Function.update_of_ne hqj]
  | s j =>
      have hj : p j = 0 := hx j (by simp [gkGateQubits])
      have hR : gkSRule 0 = (false, 0) := by decide
      simp only [gkGateUpdate, hj, hR]
      refine Prod.ext (by simp [gkSignPhase]) ?_
      funext q
      by_cases hqj : q = j
      · subst hqj; simp [hj]
      · simp [Function.update_of_ne hqj]
  | cnot j t hjt =>
      have hj : p j = 0 := hx j (by simp [gkGateQubits])
      have ht : p t = 0 := hx t (by simp [gkGateQubits])
      have hR : gkCnotRule 0 0 = (false, 0, 0) := by decide
      simp only [gkGateUpdate, hj, ht, hR]
      refine Prod.ext (by simp [gkSignPhase]) ?_
      funext q
      by_cases hqt : q = t
      · subst hqt; simp [ht]
      · by_cases hqj : q = j
        · subst hqj; simp [Function.update_of_ne hqt, hj]
        · simp [Function.update_of_ne hqt, Function.update_of_ne hqj]

/-- A circuit fixes a phased Pauli string that is the identity on every qubit it touches. -/
private theorem gkCircuitUpdate_eq_self_of_zero {n : ℕ} (C : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) (hx : ∀ g ∈ C, ∀ q ∈ gkGateQubits g, x.2 q = 0) :
    gkCircuitUpdate C x = x := by
  induction C with
  | nil => rfl
  | cons g C ih =>
      rw [gkCircuitUpdate, gkGateUpdate_eq_self_of_zero g x (hx g List.mem_cons_self)]
      exact ih (fun h hh => hx h (List.mem_cons_of_mem g hh))

/-- Row-echelon support scheduling discharges preservation from pairwise
separation of active row supports. -/
theorem gk_multi_pauli_pivot_exists_of_row_echelon_support
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (active : Fin m → Finset (Fin n))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hpiv : ∀ i, pivots i ∈ active i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (active i) (active j))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hsupport : ∀ i g, g ∈ circuits i → gkGateQubits g ⊆ active i)
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
  -- Each row is the identity outside its active support: its own circuit stays inside
  -- that support and ends at a single pivot, which lies in it.
  have hzero : ∀ i k, k ∉ active i → (gens i).2 k = 0 := by
    intro i k hk
    have hk' : k ≠ pivots i := fun h => hk (by rw [h]; exact hpiv i)
    have hfix := gkCircuitUpdate_apply_of_not_mem (circuits i) (gens i) k
      (fun g hg hkg => hk (hsupport i g hg hkg))
    rw [hstep i] at hfix
    simpa [Function.update_of_ne hk'] using hfix.symm
  -- Another row's circuit acts only on qubits where this row is the identity.
  have hraw : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i := by
    intro i j hij
    apply gkCircuitUpdate_eq_self_of_zero
    intro g hg q hq
    exact hzero i q (Finset.disjoint_right.mp (hdisj i j hij) (hsupport j g hg hq))
  apply gk_multi_pauli_pivot_exists_of_disjoint_support gens pivots circuits hnonzero hstep hraw
  · intro i j g hij hg
    have hsub : gkGateQubits g ⊆ active j := hsupport j g hg
    have hnot : pivots i ∉ active j := by
      exact Finset.disjoint_left.mp (hdisj i j hij) (hpiv i)
    exact fun hpg => hnot (hsub hpg)
  · exact hcost

end Coelestis.QuantumInformation
