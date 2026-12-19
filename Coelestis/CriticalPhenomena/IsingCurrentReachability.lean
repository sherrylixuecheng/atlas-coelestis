import Coelestis.CriticalPhenomena.IsingCurrentFixedUnion

/-!
# CP-20 · Random-current switching on the connection event

Each edge unit carries its own label. A walk in the union can revisit
edges. Toggle each traversed label by symmetric difference, so that
repeated traversals cancel and only the two endpoint sources survive.
The weighted identity is for a common weight per labelled allocation.
It does not yet identify this series with the Ising derivatives.
-/

set_option autoImplicit false
open Set
open scoped symmDiff
namespace Coelestis.CriticalPhenomena

variable {E V : Type*} [Finite E] [DecidableEq V]

def currentAdjacent (incident : V → Set E) (U : Set E) (a b : V) : Prop :=
  a ≠ b ∧ ∃ e ∈ U, ∀ v, e ∈ incident v ↔ v = a ∨ v = b

def currentEnds (a b v : V) : ℕ := ((if v = a then 1 else 0) + (if v = b then 1 else 0)) % 2

/-- The mod-two support of any connecting walk has exactly the required boundary. -/
theorem current_connection_boundary (incident : V → Set E) (U : Set E) (a b : V)
    (h : Relation.ReflTransGen (currentAdjacent incident U) a b) :
    ∃ P : Set E, P ⊆ U ∧ ∀ v, isingCurrentParity incident P v = currentEnds a b v := by
  induction h with
  | refl =>
    refine ⟨∅, Set.empty_subset _, fun v => ?_⟩
    by_cases hv : v = a <;> simp [isingCurrentParity, currentEnds, hv]
  | @tail x y _ hxy ih =>
    obtain ⟨P, hp, hpar⟩ := ih
    obtain ⟨hne, e, he, edge⟩ := hxy
    refine ⟨P ∆ {e}, ?_, fun v => ?_⟩
    · intro z hz
      rw [Set.symmDiff_def] at hz
      rcases hz with hz | hz
      · exact hp hz.1
      · have hz' : z = e := hz.1
        exact hz'.symm ▸ he
    · have single : isingCurrentParity incident {e} v = currentEnds x y v := by
        by_cases hx : v = x
        · subst v
          have hi : e ∈ incident x := (edge x).mpr (Or.inl rfl)
          rw [isingCurrentParity, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi)]
          simp [currentEnds, hne]
        by_cases hy : v = y
        · subst v
          have hi : e ∈ incident y := (edge y).mpr (Or.inr rfl)
          rw [isingCurrentParity, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi)]
          simp [currentEnds, hne.symm]
        have hz : ({e} : Set E) ∩ incident v = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
          rintro ⟨rfl, hm⟩
          exact ((edge v).mp hm).elim hx hy
        simp [isingCurrentParity, hz, currentEnds, hx, hy]
      rw [ising_current_path_toggle, hpar, single]
      unfold currentEnds
      split_ifs <;> norm_num

/-- On each connected union the weighted sum is unchanged by switching
the source pair. The index can range over arbitrarily large finite unions. -/
theorem current_connected_series {I : Type*} {F : I → Type*} [∀ i, Finite (F i)]
    (incident : ∀ i, V → Set (F i)) (U : ∀ i, Set (F i)) (a b : V)
    (conn : ∀ i, Relation.ReflTransGen (currentAdjacent (incident i) (U i)) a b)
    (s : V → ℕ) (hs : ∀ v, s v < 2) (w : I → ℝ) :
    (∑' i, w i * (Nat.card {C : Set (F i) // C ⊆ U i ∧
      ∀ v, isingCurrentParity (incident i) C v = s v} : ℝ)) =
    ∑' i, w i * (Nat.card {C : Set (F i) // C ⊆ U i ∧
      ∀ v, isingCurrentParity (incident i) C v = (s v + currentEnds a b v) % 2} : ℝ) := by
  apply tsum_congr
  intro i
  obtain ⟨P, hp, hpar⟩ := current_connection_boundary (incident i) (U i) a b (conn i)
  have H := ising_current_fixed_union_count (incident i) P (U i) hp s hs (w i)
  rw [show isingCurrentParity (incident i) P = currentEnds a b from funext hpar] at H
  exact H

end Coelestis.CriticalPhenomena
