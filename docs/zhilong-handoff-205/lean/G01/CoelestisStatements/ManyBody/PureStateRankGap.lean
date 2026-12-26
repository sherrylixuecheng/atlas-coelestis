import QM.ManyBody.OccupationTail

/-!
# MB-10 · No pure N-fermion state has a one-body density matrix of rank N + 1

In any finite number of modes, the one-body density matrix of a normalized state with `N`
particles cannot have rank exactly `N + 1`. The ordinary Pauli bounds `0 ≤ n ≤ 1` and
`∑ n = N` allow such occupations (`N / (N + 1)` on `N + 1` modes), so this is a genuine pure-state
constraint. Rank `N` (a determinant) and rank `N + 2` do occur.

Proof idea: `occupation_le_sum_compl` bounds the smallest occupation of any `N + 1` natural
orbitals by the total occupation outside them. If those are all the occupied ones the bound is
zero.

Not covered: the general pure-state representability criterion.
Catalogue id MB-10.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open QM.ManyBody Matrix

/-- In natural orbitals the number of occupied modes is not `N + 1`. -/
theorem occupied_card_ne_succ {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) {n : Fin d → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    (Finset.univ.filter fun i => n i ≠ 0).card ≠ N + 1 := by
  sorry

/-- The one-body density matrix of a pure `N`-particle state never has rank `N + 1`. -/
theorem rdm1_rank_ne_succ {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) :
    (rdm1 Ψ).rank ≠ N + 1 := by
  sorry

end Coelestis.ManyBody
