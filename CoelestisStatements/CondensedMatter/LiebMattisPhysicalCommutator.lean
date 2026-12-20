import CoelestisStatements.CondensedMatter.LiebMattisSectorLadder

/-!
# CD-22 · Physical spin ladder commutator in the finite occupation basis

For spin one-half on a finite site set, lower by taking the transpose of
the one-spin deletion matrix. In the sector with (r+1) down sites the
raising–lowering commutator is twice the magnetization times the identity.
Common upper and lower one-step neighbors occur in matching pairs for
distinct configurations. On the diagonal, the counts are the numbers of
up and down spins respectively. This identifies the commutator for the
same matrices that intertwine the weighted exchange Hamiltonians.
Reference multiplet identification and energy ordering remain separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open QM.ManyBody Matrix Finset
open scoped BigOperators

private theorem spin_sector_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (P : Finset V → Prop) [DecidablePred P] :
    ((univ : Finset (SpinSector V n)).filter fun s => P s.val).card =
      ((univ : Finset V).powersetCard n |>.filter P).card := by
  apply Finset.card_bij (fun s _ => s.val)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, s.property⟩, hs⟩
  · intro s _ t _ h
    exact Subtype.ext h
  · intro t ht
    obtain ⟨htc, htp⟩ := mem_filter.mp ht
    exact ⟨⟨t, (mem_powersetCard.mp htc).2⟩, mem_filter.mpr ⟨mem_univ _, htp⟩, rfl⟩

/-- The finite spin-half ladder commutator equals twice the magnetization. -/
theorem lieb_mattis_physical_ladder_commutator {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    liebMattisRaise (V := V) (r + 1) * (liebMattisRaise (r + 1))ᵀ -
        (liebMattisRaise r)ᵀ * liebMattisRaise r =
      ((Fintype.card V : ℝ) - 2 * ((r + 1 : ℕ) : ℝ)) •
        (1 : Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ) := by
  classical
  ext s t
  let U := s.val ∪ t.val
  let I := s.val ∩ t.val
  have hS : s.val.card = r + 1 := s.property
  have hT : t.val.card = r + 1 := t.property
  have hCount : U.card + I.card = 2 * (r + 1) := by
    dsimp [U, I]
    rw [card_union_add_card_inter, hS, hT]
    omega
  have hUpper :
      ((liebMattisRaise (V := V) (r + 1) * (liebMattisRaise (r + 1))ᵀ :
          Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ) s t) =
        (((univ : Finset V).powersetCard (r + 2) |>.filter (U ⊆ ·)).card : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, liebMattisRaise, ite_mul, one_mul, zero_mul,
      ← ite_and, ← union_subset_iff, Finset.sum_boole, U, spin_sector_filter_card]
  have hLowerSet : ((univ : Finset V).powersetCard r).filter (· ⊆ I) = I.powersetCard r := by
    ext u
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  have hLower :
      (((liebMattisRaise (V := V) r)ᵀ * liebMattisRaise r :
          Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ) s t) =
        ((I.powersetCard r).card : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, liebMattisRaise, ite_mul, one_mul, zero_mul,
      ← ite_and, ← subset_inter_iff, Finset.sum_boole]
    rw [spin_sector_filter_card r (fun u : Finset V => u ⊆ s.val ∩ t.val)]
    exact congrArg (fun S : Finset (Finset V) => (S.card : ℝ)) hLowerSet
  rw [Matrix.sub_apply, hUpper, hLower, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hst : s = t
  · subst t
    have hId : I = s.val := inter_self _
    have hUd : U = s.val := union_self _
    simp only [hId, hUd, card_powersetCard, hS, ite_true, mul_one]
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
      card_univ, hS, show r + 2 - (r + 1) = 1 by omega, Nat.choose_one_right,
      Nat.choose_succ_self_right, Nat.cast_sub (hS ▸ card_le_univ s.val), Nat.cast_add, Nat.cast_one]
    ring
  · have hU : r + 1 < U.card := by
      apply lt_of_le_of_ne (hS ▸ card_le_card (subset_union_left : s.val ⊆ U))
      intro he
      have hₛ : s.val = U := eq_of_subset_of_card_le subset_union_left (by omega)
      have hₜ : t.val = U := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hst (Subtype.ext (hₛ.trans hₜ.symm))
    simp only [hst, ite_false, mul_zero, sub_eq_zero, Nat.cast_inj, card_powersetCard]
    by_cases hEq : U.card = r + 2
    · have hI : I.card = r := by omega
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
        hEq, Nat.sub_self, hI, Nat.choose_zero_right, Nat.choose_self]
    · have hBig : r + 2 < U.card := by omega
      have hEmpty : ((univ : Finset V).powersetCard (r + 2) |>.filter (U ⊆ ·)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hcard, hsub⟩ := mem_filter.mp hu
        have hle := card_le_card hsub
        rw [(mem_powersetCard.mp hcard).2] at hle
        omega
      rw [hEmpty, card_empty, Nat.choose_eq_zero_of_lt (show I.card < r by omega)]

/-- Lowering sends a nonzero positive-magnetization eigenvector of the physical
Heisenberg sector Hamiltonian to a nonzero eigenvector at the same energy. -/
theorem lieb_mattis_physical_descent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ)
    (v : SpinSector V (r + 1) → ℝ) (E : ℝ)
    (hv : v ≠ 0) (hMag : 2 * (r + 1) < Fintype.card V)
    (hEig : heisenberg G A J (r + 1) *ᵥ v = E • v) :
    (liebMattisRaise (r + 1))ᵀ *ᵥ v ≠ 0 ∧
      heisenberg G A J (r + 2) *ᵥ ((liebMattisRaise (r + 1))ᵀ *ᵥ v) =
        E • ((liebMattisRaise (r + 1))ᵀ *ᵥ v) := by
  let R : Matrix (SpinSector V (r + 1)) (SpinSector V (r + 2)) ℝ := liebMattisRaise (r + 1)
  let Q : Matrix (SpinSector V r) (SpinSector V (r + 1)) ℝ := liebMattisRaise r
  change Rᵀ *ᵥ v ≠ 0 ∧ heisenberg G A J (r + 2) *ᵥ (Rᵀ *ᵥ v) = E • (Rᵀ *ᵥ v)
  have hRL := congrArg
    (fun M : Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ => v ⬝ᵥ (M *ᵥ v))
    (lieb_mattis_physical_ladder_commutator (V := V) r)
  have hRL' :
      v ⬝ᵥ ((R * Rᵀ - Qᵀ * Q) *ᵥ v) =
        v ⬝ᵥ ((((Fintype.card V : ℝ) - 2 * ((r + 1 : ℕ) : ℝ)) •
          (1 : Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ)) *ᵥ v) := hRL
  simp only [sub_mulVec, ← mulVec_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul] at hRL'
  have hRdot : v ⬝ᵥ (R *ᵥ (Rᵀ *ᵥ v)) = (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
    simpa only [transpose_transpose] using dotProduct_transpose_mulVec Rᵀ v (Rᵀ *ᵥ v)
  rw [hRdot, dotProduct_transpose_mulVec Q v (Q *ᵥ v)] at hRL'
  have hP : 0 < v ⬝ᵥ v := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    · exact fun h => hv (dotProduct_self_eq_zero.mp h.symm)
  have hMagR : 0 < (Fintype.card V : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hMag)
  refine ⟨?_, ?_⟩
  · intro he
    rw [he, dotProduct_zero] at hRL'
    have hQ : 0 ≤ (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith [mul_pos hMagR hP]
  · have hComm := congrArg Matrix.transpose
      (lieb_mattis_raise_intertwines_heisenberg G A J (r + 1))
    simp only [Matrix.transpose_mul, (heisenberg_isSymm G A J (r := r + 1)).eq,
      (heisenberg_isSymm G A J (r := r + 2)).eq] at hComm
    change Rᵀ * heisenberg G A J (r + 1) = heisenberg G A J (r + 2) * Rᵀ at hComm
    rw [mulVec_mulVec, ← hComm, ← mulVec_mulVec, hEig, Matrix.mulVec_smul]

end Coelestis.CondensedMatter
