import Coelestis.CriticalPhenomena.IsingCurrentPathSwitch

/-!
# CP-20 · Fixed-union random-current source switching

For a fixed labelled multiset of edge units, the two colors are
complementary. Their source parities therefore determine each
other from the parity of the union. Switching along a prescribed
path preserves the count of two-color allocations, and hence
the total weight when each allocation carries the same weight.
Building the path on the connectivity event and summing over
unions with the current-series weights remain separate.
-/

set_option autoImplicit false
open Set
open scoped symmDiff

namespace Coelestis.CriticalPhenomena

theorem ising_current_complement_parity {E V : Type*} [Finite E]
    (incident : V → Set E) (U C : Set E) (hC : C ⊆ U) (v : V) :
    isingCurrentParity incident (U \ C) v =
      (isingCurrentParity incident U v + isingCurrentParity incident C v) % 2 := by
  have h : U ∆ C = U \ C := by
    rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hC, Set.union_empty]
  rw [← h, ising_current_path_toggle]

theorem ising_current_fixed_union_count {E V : Type*} [Finite E]
    (incident : V → Set E) (P U : Set E) (hP : P ⊆ U)
    (b : V → ℕ) (hb : ∀ v, b v < 2) (weight : ℝ) :
    weight * (Nat.card {C : Set E // C ⊆ U ∧
      ∀ v, isingCurrentParity incident C v = b v} : ℝ) =
    weight * (Nat.card {C : Set E // C ⊆ U ∧
      ∀ v, isingCurrentParity incident C v =
        (b v + isingCurrentParity incident P v) % 2} : ℝ) := by
  obtain ⟨e⟩ := ising_current_switch_equiv incident P U hP b hb
  rw [Nat.card_congr e]

end Coelestis.CriticalPhenomena