import Mathlib

/-!
# CP-20 · Switching finite Ising current assignments along a prescribed path

Represent parallel current units by labelled edge copies. A fixed
path of edge copies is switched between the two colors by symmetric
difference. This toggles source parity at exactly the odd-degree
vertices of the path. Switching is an exact bijection of colorings
with the corresponding source constraints. The weighted current
expansion and construction of a suitable path from a connectivity
event are separate parts of the random-current argument.
-/

set_option autoImplicit false
open Set
open scoped symmDiff

namespace Coelestis.CriticalPhenomena

noncomputable def isingCurrentParity {E V : Type*} (incident : V → Set E) (C : Set E) (v : V) : ℕ :=
  (C ∩ incident v).ncard % 2

theorem ising_current_path_toggle {E V : Type*} [Finite E]
    (incident : V → Set E) (C P : Set E) (v : V) :
    isingCurrentParity incident (C ∆ P) v =
      (isingCurrentParity incident C v + isingCurrentParity incident P v) % 2 := by
  have hdist : (C ∆ P) ∩ incident v = (C ∩ incident v) ∆ (P ∩ incident v) := by
    ext e
    simp only [Set.symmDiff_def, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [isingCurrentParity, hdist]
  let A := C ∩ incident v
  let B := P ∩ incident v
  change (A ∆ B).ncard % 2 = ((A.ncard % 2) + (B.ncard % 2)) % 2
  have hA : A.Finite := Set.toFinite _
  have hB : B.Finite := Set.toFinite _
  have hpartA := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (t := B)) hA
  have hpartB := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (t := A)) hB
  have hdiffA : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdiffB : B \ (B ∩ A) = B \ A := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hdiffA] at hpartA
  rw [hdiffB, Set.inter_comm B A] at hpartB
  rw [Set.symmDiff_def, Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  omega

theorem ising_current_switch_equiv {E V : Type*} [Finite E]
    (incident : V → Set E) (P allowed : Set E) (hP : P ⊆ allowed)
    (b : V → ℕ) (hb : ∀ v, b v < 2) :
    Nonempty ({C : Set E // C ⊆ allowed ∧ ∀ v, isingCurrentParity incident C v = b v} ≃
      {C : Set E // C ⊆ allowed ∧ ∀ v, isingCurrentParity incident C v =
        (b v + isingCurrentParity incident P v) % 2}) := by
  let sw : Set E → Set E := fun C => C ∆ P
  have hinv (C : Set E) : sw (sw C) = C := symmDiff_symmDiff_cancel_right P C
  have hs (C : Set E) (hC : C ⊆ allowed) : sw C ⊆ allowed := by
    intro e he
    change e ∈ C ∆ P at he
    rw [Set.symmDiff_def] at he
    exact he.elim (fun h => hC h.1) (fun h => hP h.1)
  refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · intro C
    refine ⟨sw C.1, hs _ C.2.1, ?_⟩
    intro v
    dsimp only [sw]
    rw [ising_current_path_toggle, C.2.2]
  · intro C
    refine ⟨sw C.1, hs _ C.2.1, ?_⟩
    intro v
    dsimp only [sw]
    rw [ising_current_path_toggle, C.2.2]
    have hp : isingCurrentParity incident P v < 2 := Nat.mod_lt _ (by decide)
    have hb' := hb v
    omega
  · intro C
    exact Subtype.ext (hinv C.1)
  · intro C
    exact Subtype.ext (hinv C.1)

theorem ising_current_parity_self_toggle {E V : Type*} [Finite E]
    (incident : V → Set E) (C : Set E) (v : V) :
    isingCurrentParity incident (C ∆ C) v = 0 := by
  rw [symmDiff_self]
  simp [isingCurrentParity]

end Coelestis.CriticalPhenomena
