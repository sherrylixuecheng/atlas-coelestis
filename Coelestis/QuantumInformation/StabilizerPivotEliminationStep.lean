import Coelestis.QuantumInformation.StabilizerTableauSynthesis

/-!
# QI-125 · One-step pivot-elimination invariant

This module isolates the finite combinatorial invariant needed by a recursive
tableau synthesis.  A pivot step removes one unresolved generator and leaves
all previously resolved rows fixed.  The theorem is independent of a chosen
gate implementation, so it can be reused by a binary-symplectic elimination
module once that module supplies the step data.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

structure PivotEliminationStep (m : ℕ) where
  unresolved : Finset (Fin m)
  pivot : Fin m
  pivot_mem : pivot ∈ unresolved
  next : Finset (Fin m)
  next_subset : next ⊆ unresolved.erase pivot
  resolved_fixed : ∀ i, i ∉ unresolved → i ∉ next

theorem PivotEliminationStep.card_next_lt (S : PivotEliminationStep m) :
    S.next.card < S.unresolved.card := by
  have hle : S.next.card ≤ (S.unresolved.erase S.pivot).card :=
    Finset.card_le_card S.next_subset
  have herase : (S.unresolved.erase S.pivot).card + 1 = S.unresolved.card := by
    simpa [Finset.card_erase_of_mem S.pivot_mem]
  omega

theorem PivotEliminationStep.unresolved_empty_after
    (steps : ℕ → PivotEliminationStep m)
    (hdecr : ∀ k, (steps (k + 1)).unresolved.card < (steps k).unresolved.card)
    (hbound : (steps 0).unresolved.card ≤ m) :
    ∃ k ≤ m, (steps k).unresolved = ∅ := by
  by_contra hne
  have hpos : ∀ k, 0 < (steps k).unresolved.card := by
    intro k
    exact Nat.pos_of_ne_zero (by
      intro hz
      apply hne
      exact ⟨k, Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hbound),
        Finset.card_eq_zero.mp hz⟩)
  have hiter : ∀ k, (steps k).unresolved.card + k ≤ (steps 0).unresolved.card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hdecr k
      omega
  have := hiter m
  have hm := hpos m
  omega

end Coelestis.QuantumInformation
