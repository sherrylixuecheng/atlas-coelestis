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

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open QM.ManyBody Matrix

/-- In natural orbitals the number of occupied modes is not `N + 1`. -/
theorem occupied_card_ne_succ {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) {n : Fin d → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    (Finset.univ.filter fun i => n i ≠ 0).card ≠ N + 1 := by
  classical
  let S := Finset.univ.filter fun i => n i ≠ 0
  intro hS
  have hPos (i : Fin d) (hi : i ∈ S) : 0 < n i := by
    have hNonzero : n i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hNonneg : 0 ≤ n i := by
      have hDiag : n i = ∑ s, if i ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
        simpa [hd] using rdm1_diag_re Ψ i
      rw [hDiag]
      exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
    exact lt_of_le_of_ne hNonneg hNonzero.symm
  have hSNonempty : S.Nonempty := Finset.card_pos.mp (by change 0 < S.card; rw [hS]; omega)
  let l := S.inf' hSNonempty n
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' hSNonempty n
  have hl : 0 < l := by
    dsimp only [l]
    rw [hEq]
    exact hPos i hi
  have hLow : ∀ i ∈ S, l ≤ n i := fun i hi => Finset.inf'_le n hi
  have hTail := occupation_le_sum_compl hΨ hd S hS hLow
  have hTailZero : (∑ j ∈ Sᶜ, n j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_compl.mp hj
    simpa [S] using hj'
  rw [hTailZero] at hTail
  exact (not_lt_of_ge hTail) hl

/-- The one-body density matrix of a pure `N`-particle state never has rank `N + 1`. -/
theorem rdm1_rank_ne_succ {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) :
    (rdm1 Ψ).rank ≠ N + 1 := by
  classical
  obtain ⟨u, hu, n, hd, -⟩ := natural_orbitals hΨ
  have hU := Matrix.UnitaryGroup.det_isUnit ⟨u, hu⟩
  have hDetT : IsUnit uᵀ.det := by simpa only [det_transpose] using hU
  have hDetStar : IsUnit (u.map star).det := by
    rw [← conjTranspose_transpose, det_transpose, det_conjTranspose]
    exact hU.star
  have hRank : (rdm1 (modeRotOp u Ψ)).rank = (rdm1 Ψ).rank := by
    rw [rdm1_modeRotOp hu, rank_mul_eq_left_of_isUnit_det _ _ hDetT,
      rank_mul_eq_right_of_isUnit_det _ _ hDetStar]
  have hCount : (rdm1 (modeRotOp u Ψ)).rank =
      (Finset.univ.filter fun i => n i ≠ 0).card := by
    rw [hd, rank_diagonal, Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [← hRank, hCount]
  exact occupied_card_ne_succ (hΨ.modeRotOp hu) hd

end Coelestis.ManyBody
