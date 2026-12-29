import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.Insert

/-!
# MB-02 · A finite family of annihilators has a joint vacuum

Let finitely many linear maps anticommute pairwise and square to zero on a nonzero module. Then
they have a common nonzero kernel vector. For a representation of the canonical anticommutation
relations with finitely many modes this is the first step of the uniqueness theorem: the joint
kernel `K` of the annihilators is nonzero and the representation is `Fock ⊗ K`.

Proof idea: treat the modes one at a time. If `a_i` does not already kill the current vector `w`,
replace `w` by `a_i w`; the square kills it, and the anticommutators keep the earlier modes zero.

Not covered: the identification with Fock space (unitary equivalence). The finiteness of the
family is essential; with infinitely many modes the filled state has no such vacuum.
Catalogue id MB-02.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

/-- Finitely many anticommuting square-zero maps annihilate a common nonzero vector. -/
theorem exists_joint_vacuum {K V ι : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (a : ι → Module.End K V) (hSquare : ∀ i x, a i (a i x) = 0)
    (hAnti : ∀ i j x, a i (a j x) = -a j (a i x)) (s : Finset ι) {v : V} (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ i ∈ s, a i w = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, by simp⟩
  | @insert i s _ ih =>
      obtain ⟨w, hw, hPrevious⟩ := ih
      by_cases hKill : a i w = 0
      · refine ⟨w, hw, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hKill
        · exact hPrevious j hj
      · refine ⟨a i w, hKill, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hSquare j w
        · rw [hAnti j i w, hPrevious j hj, map_zero, neg_zero]

end Coelestis.ManyBody
