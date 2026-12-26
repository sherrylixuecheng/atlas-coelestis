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
  intro hcard
  set S : Finset (Fin d) := Finset.univ.filter fun i => n i ≠ 0 with hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S n hne
  have hzero : ∑ j ∈ Sᶜ, n j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra h
    exact Finset.mem_compl.mp hj (by simp [hS, h])
  have hle : n i ≤ 0 := by
    have h := occupation_le_sum_compl hΨ hd S hcard hmin
    rwa [hzero] at h
  have hnonneg : 0 ≤ n i := by
    have h : n i = ∑ s, if i ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
      simpa [hd] using rdm1_diag_re Ψ i
    rw [h]
    exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  exact (Finset.mem_filter.mp hi).2 (le_antisymm hle hnonneg)

/-- The one-body density matrix of a pure `N`-particle state never has rank `N + 1`. -/
theorem rdm1_rank_ne_succ {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) :
    (rdm1 Ψ).rank ≠ N + 1 := by
  classical
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  have h := occupied_card_ne_succ (hΨ.modeRotOp hu) hd
  let σ : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  have hσ : ∀ i, (rdm1_isHermitian Ψ).eigenvalues (σ i) =
      (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) := by
    intro i
    simp [Matrix.IsHermitian.eigenvalues, σ]
  intro hrank
  apply h
  rw [(rdm1_isHermitian Ψ).rank_eq_card_non_zero_eigs] at hrank
  rw [← hrank, ← Fintype.card_subtype]
  exact Fintype.card_congr (σ.subtypeEquiv fun i => by rw [hσ])

end Coelestis.ManyBody
