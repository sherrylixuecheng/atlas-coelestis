import Coelestis.CriticalPhenomena.MerminWagnerSquarePressureLimitParent

/-!
# CP-11 · Thermodynamic pressure in a fixed staggered field

Even cuts preserve the checkerboard source under embedding of each fragment.
The disconnected Gibbs partition factors with the restricted profiles.
The uniform exchange seam costs then give the pressure limits on the
even ring and square torus. The previous signed infrared bounds give
zero derivative at zero field at positive inverse temperature.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators ComplexConjugate Kronecker Topology

namespace Coelestis.CriticalPhenomena

private def mw_stag_split_basis {V W S ι : Type*} (e : V ⊕ W ≃ S) :
    (S → ι) ≃ (V → ι) × (W → ι) :=
  (Equiv.arrowCongr e.symm (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow V W ι)

private def mw_stag_left_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix κ κ ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]

private def mw_stag_right_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : Matrix κ κ ℂ →ₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := (1 : Matrix ι ι ℂ) ⊗ₖ X
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ _ _
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]

open scoped Matrix.Norms.Operator in
private theorem mw_stag_reindex_partition {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hR : (Matrix.reindex e e H).IsHermitian) (β : ℝ) :
    mwQuantumPartition hR β = mwQuantumPartition hH β := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hCont : Continuous f := f.toLinearEquiv.continuous_of_finiteDimensional
  have hExp := (NormedSpace.map_exp f.toAlgHom hCont (((-β : ℝ) : ℂ) • H))
  rw [map_smul] at hExp
  rw [← Complex.ofReal_inj, mw_quantum_partition_eq_trace_exp, mw_quantum_partition_eq_trace_exp]
  change Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • f H)) = _
  refine (congrArg Matrix.trace hExp.symm).trans ?_
  change (∑ j, NormedSpace.exp (((-β : ℝ) : ℂ) • H) (e.symm j) (e.symm j)) = _
  exact e.symm.sum_comp (fun i : ι => NormedSpace.exp (((-β : ℝ) : ℂ) • H) i i)

private theorem mw_stag_split_basis_left {V W S ι : Type*} (e : V ⊕ W ≃ S)
    (x : (V → ι) × (W → ι)) (i : V) :
    (mw_stag_split_basis e).symm x (e (Sum.inl i)) = x.1 i := by
  change Sum.elim x.1 x.2 (e.symm (e (Sum.inl i))) = _
  simp

private theorem mw_stag_split_basis_right {V W S ι : Type*} (e : V ⊕ W ≃ S)
    (x : (V → ι) × (W → ι)) (i : W) :
    (mw_stag_split_basis e).symm x (e (Sum.inr i)) = x.2 i := by
  change Sum.elim x.1 x.2 (e.symm (e (Sum.inr i))) = _
  simp

private theorem mw_stag_split_site_left {V W S : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (e : V ⊕ W ≃ S) (q : ℕ) (i : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (mw_stag_split_basis e) (mwHigherSpinSite (e (Sum.inl i)) A) =
      mw_stag_left_lift (mwHigherSpinSite i A) := by
  classical
  rw [show mw_stag_left_lift (ι := V → Fin (q + 1)) (κ := W → Fin (q + 1))
      (mwHigherSpinSite i A) =
        mwHigherSpinSite i A ⊗ₖ (CertifiedGaps.piTensor
          (fun _ : W => (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ))) by
    rw [CertifiedGaps.piTensor_one]; rfl]
  ext x y
  change (mwHigherSpinSite (e (Sum.inl i)) A) ((mw_stag_split_basis e).symm x)
    ((mw_stag_split_basis e).symm y) = _
  simp only [mwHigherSpinSite, CertifiedGaps.piTensor_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [mw_stag_split_basis_left]
  rw [CertifiedGaps.piTensor_apply, CertifiedGaps.piTensor_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mw_stag_split_basis_right e x j, mw_stag_split_basis_right e y j]

private theorem mw_stag_split_site_right {V W S : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (e : V ⊕ W ≃ S) (q : ℕ) (i : W) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (mw_stag_split_basis e) (mwHigherSpinSite (e (Sum.inr i)) A) =
      mw_stag_right_lift (mwHigherSpinSite i A) := by
  classical
  rw [show mw_stag_right_lift (ι := V → Fin (q + 1)) (κ := W → Fin (q + 1))
      (mwHigherSpinSite i A) =
        (CertifiedGaps.piTensor (fun _ : V => (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ))) ⊗ₖ
          mwHigherSpinSite i A by
    rw [CertifiedGaps.piTensor_one]; rfl]
  ext x y
  change (mwHigherSpinSite (e (Sum.inr i)) A) ((mw_stag_split_basis e).symm x)
    ((mw_stag_split_basis e).symm y) = _
  simp only [mwHigherSpinSite, CertifiedGaps.piTensor_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [mw_stag_split_basis_right]
  rw [CertifiedGaps.piTensor_apply, CertifiedGaps.piTensor_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mw_stag_split_basis_left e x j, mw_stag_split_basis_left e y j]

/-- A disjoint finite Heisenberg system has the product partition using
the restrictions of its longitudinal profile on the two components. -/
theorem mw_signed_split_partition {V W S : Type} {D : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype S] [DecidableEq S] [Fintype D]
    (e : V ⊕ W ≃ S) (q : ℕ) (s : V → D → V) (t : W → D → W) (J : D → ℝ)
    (σ : S → ℝ) (β b : ℝ) :
    mwQuantumPartition (mw_finite_range_hermitian q (mwSplitRingShift e s t) J σ b) β =
      mwQuantumPartition (mw_finite_range_hermitian q s J (fun x => σ (e (Sum.inl x))) b) β *
      mwQuantumPartition (mw_finite_range_hermitian q t J (fun y => σ (e (Sum.inr y))) b) β := by
  classical
  let κ := Fin (q + 1)
  let f := Matrix.reindexStarAlgEquiv ℂ ℂ (mw_stag_split_basis (ι := κ) e)
  let l := mw_stag_left_lift (ι := V → κ) (κ := W → κ)
  let r := mw_stag_right_lift (ι := V → κ) (κ := W → κ)
  let A := mwFiniteRangeHamiltonian q s J (fun x => σ (e (Sum.inl x))) b
  let B := mwFiniteRangeHamiltonian q t J (fun y => σ (e (Sum.inr y))) b
  let H := mwFiniteRangeHamiltonian q (mwSplitRingShift e s t) J σ b
  have hL (i : V) (M : Matrix κ κ ℂ) : f (mwHigherSpinSite (e (Sum.inl i)) M) =
      l (mwHigherSpinSite i M) := mw_stag_split_site_left e q i M
  have hR (i : W) (M : Matrix κ κ ℂ) : f (mwHigherSpinSite (e (Sum.inr i)) M) =
      r (mwHigherSpinSite i M) := mw_stag_split_site_right e q i M
  have hSum (g : S → Matrix ((V → κ) × (W → κ)) ((V → κ) × (W → κ)) ℂ) :
      ∑ x, g x = (∑ i : V, g (e (Sum.inl i))) + ∑ i : W, g (e (Sum.inr i)) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hTensor : f H = l A + r B := by
    dsimp only [H, A, B, mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian]
    simp only [Fintype.sum_prod_type, map_add, map_sum, map_smul, map_neg, map_mul]
    rw [hSum, hSum]
    simp only [mwSplitRingShift, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, hL, hR]
    abel
  have hSplit : (A ⊗ₖ (1 : Matrix (W → κ) (W → κ) ℂ) +
        (1 : Matrix (V → κ) (V → κ) ℂ) ⊗ₖ B).IsHermitian := by
    change (l A + r B).IsHermitian
    rw [← hTensor]
    exact (Matrix.isHermitian_reindex_iff _).mpr
      (mw_finite_range_hermitian q (mwSplitRingShift e s t) J σ b)
  have hRe : (Matrix.reindex (mw_stag_split_basis (ι := κ) e) (mw_stag_split_basis (ι := κ) e)
      H).IsHermitian := by
    change (f H).IsHermitian
    rw [hTensor]
    exact hSplit
  rw [← mw_stag_reindex_partition (mw_stag_split_basis (ι := κ) e)
    (mw_finite_range_hermitian q (mwSplitRingShift e s t) J σ b) hRe β]
  have he : Matrix.reindex (mw_stag_split_basis (ι := κ) e) (mw_stag_split_basis (ι := κ) e) H =
      A ⊗ₖ (1 : Matrix (W → κ) (W → κ) ℂ) + (1 : Matrix (V → κ) (V → κ) ℂ) ⊗ₖ B := hTensor
  have hPart {C D : Matrix ((V → κ) × (W → κ)) ((V → κ) × (W → κ)) ℂ}
      (h : C = D) (hC : C.IsHermitian) (hD : D.IsHermitian) :
      mwQuantumPartition hC β = mwQuantumPartition hD β := by subst D; rfl
  rw [hPart he hRe hSplit]
  exact mw_quantum_partition_kronecker_sum (mw_finite_range_hermitian q s J (fun x => σ (e (Sum.inl x))) b)
    (mw_finite_range_hermitian q t J (fun y => σ (e (Sum.inr y))) b) hSplit β

private def mw_stag_join (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m + n)] :
    ZMod m ⊕ ZMod n ≃ ZMod (m + n) :=
  (((ZMod.finEquiv m).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
    finSumFinEquiv).trans (ZMod.finEquiv (m + n)).toEquiv

private theorem mw_stag_fin_equiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem mw_stag_fin_equiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  simpa only [RingEquiv.apply_symm_apply] using
    (mw_stag_fin_equiv_val ((ZMod.finEquiv n).symm x)).symm

private theorem mw_stag_join_left_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod m) :
    (mw_stag_join m n (Sum.inl x)).val = x.val := by
  simp [mw_stag_join, mw_stag_fin_equiv_val, finSumFinEquiv_apply_left, mw_stag_fin_equiv_symm_val]

private theorem mw_stag_join_right_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod n) :
    (mw_stag_join m n (Sum.inr x)).val = m + x.val := by
  simp [mw_stag_join, mw_stag_fin_equiv_val, finSumFinEquiv_apply_right, mw_stag_fin_equiv_symm_val]

private theorem mw_stag_zmod_step_val {n : ℕ} [NeZero n] (x : ZMod n) (r : ℤ)
    (hLo : 0 ≤ (x.val : ℤ) + r) (hHi : (x.val : ℤ) + r < (n : ℤ)) :
    ((x + (r : ZMod n)).val : ℤ) = (x.val : ℤ) + r := by
  have he : x + (r : ZMod n) = (((x.val : ℤ) + r : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [he, ZMod.val_intCast, Int.emod_eq_of_lt hLo hHi]

private theorem mw_stag_local_bad_count (n : ℕ) [NeZero n] (r : ℤ) :
    (Finset.univ.filter (fun x : ZMod n =>
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card ≤ r.natAbs := by
  classical
  let S := Finset.univ.filter (fun x : ZMod n =>
    ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))
  change S.card ≤ r.natAbs
  by_cases hr : 0 ≤ r
  · let T := Finset.Ico ((n : ℤ) - r) (n : ℤ)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx₁ := (Finset.mem_filter.mp hx).2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_sub_cancel]
    omega
  · let T := Finset.Ico (0 : ℤ) (-r)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx₁ := (Finset.mem_filter.mp hx).2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_zero]
    omega

private theorem mw_stag_changed_target_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (r : ℤ) :
    let e := mw_stag_join m n
    (Finset.univ.filter (fun x : ZMod (m + n) =>
      x + (r : ZMod (m + n)) ≠ e (Sum.map (fun u => u + (r : ZMod m))
        (fun v => v + (r : ZMod n)) (e.symm x)))).card ≤ 2 * r.natAbs := by
  classical
  let e := mw_stag_join m n
  let bad (x : ZMod (m + n)) :=
    x + (r : ZMod (m + n)) ≠
      e (Sum.map (fun u => u + (r : ZMod m)) (fun v => v + (r : ZMod n)) (e.symm x))
  let G (x : ZMod (m + n)) : ℕ := if bad x then 1 else 0
  have hLeft (x : ZMod m) (hx : bad (e (Sum.inl x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    rw [Equiv.symm_apply_apply, Sum.map_inl]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inl x)).val = x.val := mw_stag_join_left_val x
    have hFull := mw_stag_zmod_step_val (e (Sum.inl x)) r
      (by rw [hv]; exact hl) (by rw [hv]; omega)
    have hTarget : (e (Sum.inl (x + (r : ZMod m)))).val = (x + (r : ZMod m)).val :=
      mw_stag_join_left_val _
    rw [hFull, hv, hTarget, mw_stag_zmod_step_val x r hl hh]
  have hRight (x : ZMod n) (hx : bad (e (Sum.inr x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    rw [Equiv.symm_apply_apply, Sum.map_inr]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inr x)).val = m + x.val := mw_stag_join_right_val x
    have hFull := mw_stag_zmod_step_val (e (Sum.inr x)) r
      (by rw [hv]; omega) (by rw [hv]; omega)
    have hTarget : (e (Sum.inr (x + (r : ZMod n)))).val = m + (x + (r : ZMod n)).val :=
      mw_stag_join_right_val _
    rw [hFull, hv, hTarget]
    push_cast
    rw [mw_stag_zmod_step_val x r hl hh]
    ring
  change (Finset.univ.filter bad).card ≤ _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_sum_type]
  have hL : (∑ x : ZMod m, G (e (Sum.inl x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod m, G (e (Sum.inl x))) ≤
      (Finset.univ.filter (fun x : ZMod m =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)))).card from ?_).trans
        (mw_stag_local_bad_count m r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inl x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hLeft x hx), le_refl]
      · simp [G, hx]
  have hR : (∑ x : ZMod n, G (e (Sum.inr x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod n, G (e (Sum.inr x))) ≤
      (Finset.univ.filter (fun x : ZMod n =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card from ?_).trans
        (mw_stag_local_bad_count n r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inr x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hRight x hx), le_refl]
      · simp [G, hx]
  omega

private def mw_stag_transport_shift {A W V D : Type*} [Add A] (e : A × W ≃ V)
    (d : D → A) (s : W → D → W) (x : V) (a : D) : V :=
  e ((e.symm x).1 + d a, s (e.symm x).2 a)

private def mw_stag_cut_equiv {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) : V₁ ⊕ V₂ ≃ V :=
  (e₁.symm.sumCongr e₂.symm).trans
    ((Equiv.sumProdDistrib A B W).symm.trans ((join.prodCongr (Equiv.refl W)).trans e))

private theorem mw_stag_cut_equiv_left {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : A) (y : W) :
    mw_stag_cut_equiv join e e₁ e₂ (Sum.inl (e₁ (x, y))) = e (join (Sum.inl x), y) := by
  simp [mw_stag_cut_equiv]

private theorem mw_stag_cut_equiv_right {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : B) (y : W) :
    mw_stag_cut_equiv join e e₁ e₂ (Sum.inr (e₂ (x, y))) = e (join (Sum.inr x), y) := by
  simp [mw_stag_cut_equiv]

private theorem mw_stag_retarget_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ D : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (r : D → ℤ) (s : W → D → W) (a : D) :
    let join := mw_stag_join m n
    let cut := mw_stag_cut_equiv join e e₁ e₂
    let full := mw_stag_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_stag_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_stag_transport_shift e₂ (fun d => (r d : ZMod n)) s
    (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤
      (2 * (r a).natAbs) * Fintype.card W := by
  classical
  let join := mw_stag_join m n
  let cut := mw_stag_cut_equiv join e e₁ e₂
  let full := mw_stag_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_stag_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_stag_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let bad (x : ZMod (m + n)) := x + (r a : ZMod (m + n)) ≠
    join (Sum.map (fun u => u + (r a : ZMod m)) (fun v => v + (r a : ZMod n)) (join.symm x))
  have h (x : ZMod (m + n)) (y : W) :
      full (e (x,y)) a ≠ mwSplitRingShift cut left right (e (x,y)) a ↔ bad x := by
    obtain ⟨z, rfl⟩ := join.surjective x
    cases z with
    | inl x =>
      have he := mw_stag_cut_equiv_left join e e₁ e₂ x y
      change cut (Sum.inl (e₁ (x,y))) = e (join (Sum.inl x), y) at he
      have hs : cut.symm (e (join (Sum.inl x), y)) = Sum.inl (e₁ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inl, full, left,
        mw_stag_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inl x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inl (e₁ (x + (r a : ZMod m), s y a))) ↔ bad (join (Sum.inl x))
      rw [mw_stag_cut_equiv_left join e e₁ e₂]
      simp [bad]
    | inr x =>
      have he := mw_stag_cut_equiv_right join e e₁ e₂ x y
      change cut (Sum.inr (e₂ (x,y))) = e (join (Sum.inr x), y) at he
      have hs : cut.symm (e (join (Sum.inr x), y)) = Sum.inr (e₂ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inr, full, right,
        mw_stag_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inr x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inr (e₂ (x + (r a : ZMod n), s y a))) ↔ bad (join (Sum.inr x))
      rw [mw_stag_cut_equiv_right join e e₁ e₂]
      simp [bad]
  change (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤ _
  have hc := mw_stag_changed_target_count (m := m) (n := n) (r a)
  change (Finset.univ.filter bad).card ≤ _ at hc
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let G (x : V) : ℕ := if full x a ≠ mwSplitRingShift cut left right x a then 1 else 0
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_prod_type]
  have hsum : (∑ x : ZMod (m + n), ∑ y : W, G (e (x,y))) =
      (Finset.univ.filter bad).card * Fintype.card W := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [G, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [hsum]
  exact Nat.mul_le_mul_right _ hc

private theorem mw_stag_cut_log_bound {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type} {D : Type*} [Fintype W] [Fintype D]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (s : W → D → W) (σ : V → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ)
    (h₁ : ∀ x, σ ((mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂) (Sum.inl x)) = σ₁ x)
    (h₂ : ∀ x, σ ((mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂) (Sum.inr x)) = σ₂ x)
    (β b : ℝ) :
    let full := mw_stag_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_stag_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_stag_transport_shift e₂ (fun d => (r d : ZMod n)) s
    let logZ {X : Type} [Fintype X] [DecidableEq X] (shift : X → D → X) (profile : X → ℝ) :=
      Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J profile b) β)
    |logZ full σ - (logZ left σ₁ + logZ right σ₂)| ≤
      mwPeriodicRectangleSeamCost q J r β * (Fintype.card W : ℝ) := by
  let full := mw_stag_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_stag_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_stag_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let split := mwSplitRingShift (mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂) left right
  have hFactor := mw_signed_split_partition (mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂)
    q left right J σ β b
  simp only [h₁, h₂] at hFactor
  have hPos {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (shift : X → D → X) (profile : X → ℝ) :
      0 < mwQuantumPartition (mw_finite_range_hermitian q shift J profile b) β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hLog := congrArg Real.log hFactor
  rw [Real.log_mul (hPos left σ₁).ne' (hPos right σ₂).ne'] at hLog
  have h := mw_retargeted_log_partition_bound q full split J σ β b
  dsimp only at h
  rw [hLog] at h
  have hC : 0 ≤ 2 * |β| * mwHigherSpinCasimir q := by
    unfold mwHigherSpinCasimir
    positivity
  refine h.trans ?_
  unfold mwPeriodicRectangleSeamCost
  rw [mul_assoc (2 * |β| * mwHigherSpinCasimir q), Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast mw_stag_retarget_count e e₁ e₂ r s a

private theorem mw_stag_scale_log_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0) (hDefect : ∀ u v, 0 < u → 0 < v →
      |g (u + v) - (g u + g v)| ≤ C) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    |g (k * m) - (k : ℝ) * g m| ≤ (k : ℝ) * C := by
  induction k with
  | zero => simp [hZero]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using hC
    rw [Nat.succ_mul, Nat.cast_succ]
    have he : g (k * m + m) - ((k : ℝ) + 1) * g m =
        (g (k * m + m) - (g (k * m) + g m)) + (g (k * m) - (k : ℝ) * g m) := by
      ring
    rw [he]
    exact (abs_add_le _ _).trans
      (by linarith [add_le_add (hDefect (k * m) m (Nat.mul_pos (Nat.pos_of_ne_zero hk) hm) hm) ih])

private theorem mw_stag_scale_pressure_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0) {w : ℕ} (hw : 0 < w)
    (hDefect : ∀ u v, 0 < u → 0 < v → |g (u + v) - (g u + g v)| ≤ C * (w : ℝ))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    dist (g (k * m) / ((↑(k * m) : ℝ) * (w : ℝ))) (g m / ((m : ℝ) * (w : ℝ))) ≤
      C / (m : ℝ) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := mw_stag_scale_log_bound g (C * (w : ℝ)) (by positivity) hZero hDefect hm k
  rw [Real.dist_eq, Nat.cast_mul]
  have he : g (k * m) / ((k : ℝ) * m * w) - g m / ((m : ℝ) * w) =
      (g (k * m) - (k : ℝ) * g m) / ((k : ℝ) * m * w) := by
    field_simp
  have hDen := mul_pos (mul_pos hk' hm') hw'
  rw [he, abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  convert h using 1
  field_simp

private theorem mw_stag_pressure_bound_of_defects (L : ℕ → ℕ → ℝ) (Cx Cy : ℝ)
    (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) (hx₀ : ∀ n, L 0 n = 0) (hy₀ : ∀ m, L m 0 = 0)
    (hDefect : ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w →
      |L (u + v) w - (L u w + L v w)| ≤ Cx * (w : ℝ) ∧
      |L w (u + v) - (L w u + L w v)| ≤ Cy * (w : ℝ)) :
    ∃ p : ℝ, ∀ m n : ℕ, 0 < m → 0 < n →
      |L m n / ((m : ℝ) * (n : ℝ)) - p| ≤ Cx / (m : ℝ) + Cy / (n : ℝ) := by
  let P (m n : ℕ) := L m n / ((m : ℝ) * (n : ℝ))
  let E (m n : ℕ) := Cx / (m : ℝ) + Cy / (n : ℝ)
  have hx (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
      dist (P (k * m) n) (P m n) ≤ Cx / (m : ℝ) :=
    mw_stag_scale_pressure_bound (fun a => L a n) Cx hCx (hx₀ n) hn
      (fun u v hu hv => (hDefect u v n hu hv hn).1) hm hk
  have hy (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
      dist (P m (k * n)) (P m n) ≤ Cy / (n : ℝ) := by
    have h := mw_stag_scale_pressure_bound (fun a => L m a) Cy hCy (hy₀ m) hm
      (fun u v hu hv => (hDefect u v m hu hv hm).2) hn hk
    simpa only [P, mul_comm (m : ℝ)] using h
  have hScale (m n k l : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) :
      dist (P (k * m) (l * n)) (P m n) ≤ E m n :=
    (dist_triangle _ (P (k * m) n) _).trans
      (by simpa only [E, add_comm] using
        add_le_add (hy (k * m) n l (Nat.mul_pos hk hm) hn hl) (hx m n k hm hn hk))
  have hPair (m n u v : ℕ) (hm : 0 < m) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
      dist (P m n) (P u v) ≤ E m n + E u v := by
    refine (dist_triangle _ (P (u * m) (v * n)) _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      exact hScale m n u v hm hn hu hv
    · rw [Nat.mul_comm u m, Nat.mul_comm v n]
      exact hScale u v m n hu hv hm hn
  let S (j : ℕ) := P (j + 1) (j + 1)
  let err (j : ℕ) := E (j + 1) (j + 1)
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hSum := (h.const_mul Cx).add (h.const_mul Cy)
    simpa only [err, E, Nat.cast_succ, mul_one_div, mul_zero, add_zero] using hSum
  have hCauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hErr.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun i hi j hj => ?_⟩
    have hp := hPair (i + 1) (i + 1) (j + 1) (j + 1)
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    exact hp.trans_lt (by change err i + err j < ε; linarith [hN i hi, hN j hj])
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨p, fun m n hm hn => ?_⟩
  have h := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := P m n)).dist hp) (hErr.const_add (E m n))
    (Eventually.of_forall (fun j => hPair m n (j + 1) (j + 1)
      hm hn (Nat.succ_pos _) (Nat.succ_pos _)))
  simpa only [Real.dist_eq, P, E, add_zero] using h


private def mw_stag_profile {l : ℕ} {W V : Type*} (h : 2 ∣ l)
    (e : ZMod l × W ≃ V) (χ : W → ZMod 2) (x : V) : ℝ :=
  if ZMod.castHom h (ZMod 2) (e.symm x).1 + χ (e.symm x).2 = 0 then 1 else -1

private theorem mw_stag_join_parity_left {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (hm : 2 ∣ m) (hn : 2 ∣ n) (x : ZMod m) :
    ZMod.castHom (dvd_add hm hn) (ZMod 2) (mw_stag_join m n (Sum.inl x)) =
      ZMod.castHom hm (ZMod 2) x := by
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, mw_stag_join_left_val]

private theorem mw_stag_join_parity_right {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (hm : 2 ∣ m) (hn : 2 ∣ n) (x : ZMod n) :
    ZMod.castHom (dvd_add hm hn) (ZMod 2) (mw_stag_join m n (Sum.inr x)) =
      ZMod.castHom hn (ZMod 2) x := by
  have hm0 : (m : ZMod 2) = 0 := by simpa using (ZMod.natCast_eq_zero_iff m 2).2 hm
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, mw_stag_join_right_val, Nat.cast_add, hm0,
    zero_add]

private theorem mw_stag_cut_profile_left {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type*} (e : ZMod (m + n) × W ≃ V)
    (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (hm : 2 ∣ m) (hn : 2 ∣ n) (χ : W → ZMod 2) (x : V₁) :
    mw_stag_profile (dvd_add hm hn) e χ
      (mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂ (Sum.inl x)) =
      mw_stag_profile hm e₁ χ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e₁.surjective x
  simp only [mw_stag_cut_equiv_left, mw_stag_profile, Equiv.symm_apply_apply,
    mw_stag_join_parity_left hm hn]

private theorem mw_stag_cut_profile_right {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type*} (e : ZMod (m + n) × W ≃ V)
    (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (hm : 2 ∣ m) (hn : 2 ∣ n) (χ : W → ZMod 2) (x : V₂) :
    mw_stag_profile (dvd_add hm hn) e χ
      (mw_stag_cut_equiv (mw_stag_join m n) e e₁ e₂ (Sum.inr x)) =
      mw_stag_profile hn e₂ χ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e₂.surjective x
  simp only [mw_stag_cut_equiv_right, mw_stag_profile, Equiv.symm_apply_apply,
    mw_stag_join_parity_right hm hn]

private def mw_stag_rectangle_profile {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n)
    (x : ZMod m × ZMod n) : ℝ :=
  if ZMod.castHom hm (ZMod 2) x.1 + ZMod.castHom hn (ZMod 2) x.2 = 0 then 1 else -1

private theorem mw_stag_rectangle_profile_diag {n : ℕ} (h : 2 ∣ n) :
    mw_stag_rectangle_profile h h = mwEvenSquareSign h := by
  funext x
  unfold mw_stag_rectangle_profile mwEvenSquareSign mwEvenRingSign
  rw [map_add]

private noncomputable def mw_stag_ring_log {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (m : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if h : 2 ∣ m then
    letI : NeZero m := ⟨hm⟩
    Real.log (mwQuantumPartition (mw_finite_range_hermitian q
      (fun (x : ZMod m) a => x + (r a : ZMod m)) J (mwEvenRingSign h) b) β)
  else 0

private noncomputable def mw_stag_rectangle_log {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (m n : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else if hu : 2 ∣ m then if hv : 2 ∣ n then
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition (mw_finite_range_hermitian q
      (fun (x : ZMod m × ZMod n) a => (x.1 + ((r a).1 : ZMod m), x.2 + ((r a).2 : ZMod n)))
      J (mw_stag_rectangle_profile hu hv) b) β)
  else 0 else 0

private theorem mw_stag_even_twice (n : ℕ) : 2 ∣ 2 * n := ⟨n, rfl⟩

private theorem mw_stag_twice_succ_ne (n : ℕ) : 2 * (n + 1) ≠ 0 := by omega

private theorem mw_stag_profile_ring {n : ℕ} (h : 2 ∣ n) :
    mw_stag_profile h (Equiv.prodUnique (ZMod n) PUnit) (fun _ => 0) = mwEvenRingSign h := by
  funext x
  change (if ZMod.castHom h (ZMod 2) x + 0 = 0 then 1 else -1) = _
  rw [add_zero]
  rfl

private theorem mw_stag_profile_rectangle {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n) :
    mw_stag_profile hm (Equiv.refl (ZMod m × ZMod n)) (ZMod.castHom hn (ZMod 2)) =
      mw_stag_rectangle_profile hm hn := rfl

private theorem mw_stag_profile_rectangle_swap {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n) :
    mw_stag_profile hm (Equiv.prodComm (ZMod m) (ZMod n)) (ZMod.castHom hn (ZMod 2)) =
      mw_stag_rectangle_profile hn hm := by
  funext x
  change (if ZMod.castHom hm (ZMod 2) x.2 + ZMod.castHom hn (ZMod 2) x.1 = 0 then 1 else -1) = _
  rw [add_comm]
  rfl

set_option maxHeartbeats 1200000 in
private theorem mw_stag_ring_defect {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hm : 2 ∣ u) (hn : 2 ∣ v) :
    |mw_stag_ring_log q J r β b (u + v) -
        (mw_stag_ring_log q J r β b u + mw_stag_ring_log q J r β b v)| ≤
      mwPeriodicRectangleSeamCost q J r β := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  have hsum : u + v ≠ 0 := by omega
  have : NeZero (u + v) := ⟨hsum⟩
  let e := Equiv.prodUnique (ZMod (u + v)) PUnit
  let e₁ := Equiv.prodUnique (ZMod u) PUnit
  let e₂ := Equiv.prodUnique (ZMod v) PUnit
  let χ (_ : PUnit) : ZMod 2 := 0
  have h := mw_stag_cut_log_bound e e₁ e₂ q J r (fun (_ : PUnit) _ => PUnit.unit)
    (mw_stag_profile (dvd_add hm hn) e χ) (mw_stag_profile hm e₁ χ) (mw_stag_profile hn e₂ χ)
    (mw_stag_cut_profile_left e e₁ e₂ hm hn χ) (mw_stag_cut_profile_right e e₁ e₂ hm hn χ) β b
  dsimp only [mw_stag_transport_shift, e, e₁, e₂, χ] at h
  simp only [mw_stag_profile_ring, Fintype.card_punit, Nat.cast_one, mul_one] at h
  simp only [mw_stag_ring_log, dite_eq_right hsum, dite_eq_right hu.ne', dite_eq_right hv.ne',
    dite_eq_left (dvd_add hm hn), dite_eq_left hm, dite_eq_left hn]
  exact h

set_option maxHeartbeats 1200000 in
private theorem mw_stag_rectangle_defects {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hm : 2 ∣ u) (hn : 2 ∣ v) (hk : 2 ∣ w) :
    let L := mw_stag_rectangle_log q J r β b
    |L (u + v) w - (L u w + L v w)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β * (w : ℝ) ∧
    |L w (u + v) - (L w u + L w v)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β * (w : ℝ) := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero w := ⟨hw.ne'⟩
  have hsum : u + v ≠ 0 := by omega
  have : NeZero (u + v) := ⟨hsum⟩
  let e := Equiv.refl (ZMod (u + v) × ZMod w)
  let e₁ := Equiv.refl (ZMod u × ZMod w)
  let e₂ := Equiv.refl (ZMod v × ZMod w)
  let f := Equiv.prodComm (ZMod (u + v)) (ZMod w)
  let f₁ := Equiv.prodComm (ZMod u) (ZMod w)
  let f₂ := Equiv.prodComm (ZMod v) (ZMod w)
  let χ := ZMod.castHom hk (ZMod 2)
  have hx := mw_stag_cut_log_bound e e₁ e₂ q J (fun a => (r a).1)
    (fun (y : ZMod w) a => y + ((r a).2 : ZMod w))
    (mw_stag_profile (dvd_add hm hn) e χ) (mw_stag_profile hm e₁ χ) (mw_stag_profile hn e₂ χ)
    (mw_stag_cut_profile_left e e₁ e₂ hm hn χ) (mw_stag_cut_profile_right e e₁ e₂ hm hn χ) β b
  have hy := mw_stag_cut_log_bound f f₁ f₂ q J (fun a => (r a).2)
    (fun (x : ZMod w) a => x + ((r a).1 : ZMod w))
    (mw_stag_profile (dvd_add hm hn) f χ) (mw_stag_profile hm f₁ χ) (mw_stag_profile hn f₂ χ)
    (mw_stag_cut_profile_left f f₁ f₂ hm hn χ) (mw_stag_cut_profile_right f f₁ f₂ hm hn χ) β b
  dsimp only [mw_stag_transport_shift, e, e₁, e₂, χ] at hx
  dsimp only [mw_stag_transport_shift, f, f₁, f₂, χ] at hy
  simp only [mw_stag_profile_rectangle, ZMod.card] at hx
  simp only [mw_stag_profile_rectangle_swap, ZMod.card] at hy
  refine ⟨?_, ?_⟩
  all_goals
    dsimp only [mw_stag_rectangle_log]
    simp only [dite_eq_right hu.ne', dite_eq_right hv.ne', dite_eq_right hw.ne',
      dite_eq_right hsum, dite_eq_left hm, dite_eq_left hn, dite_eq_left hk,
      dite_eq_left (dvd_add hm hn)]
  · exact hx
  · exact hy

private theorem mw_stag_seam_nonneg {D : Type*} [Fintype D] (q : ℕ) (J : D → ℝ)
    (r : D → ℤ) (β : ℝ) : 0 ≤ mwPeriodicRectangleSeamCost q J r β := by
  unfold mwPeriodicRectangleSeamCost mwHigherSpinCasimir
  positivity

/-- Fixed staggered field on the even periodic ring has a pressure limit. -/
theorem mw_even_ring_staggered_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1))) a => x + (r a : ZMod (2 * (n + 1)))) J
      (mwEvenRingSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 p) := by
  let L := fun n => mw_stag_ring_log q J r β b (2 * n)
  let C := mwPeriodicRectangleSeamCost q J r β
  have hC := mw_stag_seam_nonneg q J r β
  have hDefect (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      |L (m + n) - (L m + L n)| ≤ C := by
    simpa only [L, C, Nat.mul_add] using mw_stag_ring_defect q J r β b (2 * m) (2 * n)
      (by omega) (by omega) (mw_stag_even_twice m) (mw_stag_even_twice n)
  obtain ⟨p, hp⟩ := mw_almost_additive_ring_pressure L C hC
    (by simp [L, mw_stag_ring_log]) hDefect
  have h := (hp.comp (tendsto_add_atTop_nat 1)).div_const 2
  refine ⟨p / 2, ?_⟩
  change Tendsto (fun n : ℕ => (L (n + 1) / (↑(n + 1) : ℝ)) / 2) atTop (𝓝 (p / 2)) at h
  simpa only [L, mw_stag_ring_log, mw_stag_twice_succ_ne, mw_stag_even_twice,
    dite_false, dite_true, mwFiniteRangePressure, ZMod.card, Nat.cast_mul, Nat.cast_ofNat,
    div_div, mul_comm (2 : ℝ)] using h
/-- Fixed checkerboard field on the even square torus has a pressure limit. -/
theorem mw_even_square_staggered_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) a =>
        mwFiniteRangeSquareShift (r a) x) J
      (mwEvenSquareSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 p) := by
  let L := fun m n => mw_stag_rectangle_log q J r β b (2 * m) (2 * n)
  let Cx := mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β * 2
  let Cy := mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β * 2
  have hCx : 0 ≤ Cx := mul_nonneg (mw_stag_seam_nonneg q J _ β) (by norm_num)
  have hCy : 0 ≤ Cy := mul_nonneg (mw_stag_seam_nonneg q J _ β) (by norm_num)
  have hDefect (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      |L (u + v) w - (L u w + L v w)| ≤ Cx * (w : ℝ) ∧
      |L w (u + v) - (L w u + L w v)| ≤ Cy * (w : ℝ) := by
    simpa only [L, Cx, Cy, Nat.mul_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      mw_stag_rectangle_defects q J r β b (2 * u) (2 * v) (2 * w) (by omega) (by omega)
        (by omega) (mw_stag_even_twice u) (mw_stag_even_twice v) (mw_stag_even_twice w)
  obtain ⟨p, hp⟩ := mw_stag_pressure_bound_of_defects L Cx Cy hCx hCy
    (by simp [L, mw_stag_rectangle_log])
    (fun m => by simp [L, mw_stag_rectangle_log])
    hDefect
  let P (n : ℕ) := L (n + 1) (n + 1) / ((↑(n + 1) : ℝ) * (↑(n + 1) : ℝ))
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hErr : Tendsto (fun n : ℕ => Cx / (↑(n + 1) : ℝ) + Cy / (↑(n + 1) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Nat.cast_succ, mul_one_div, mul_zero, add_zero] using (h.const_mul Cx).add (h.const_mul Cy)
  have hLimit : Tendsto P atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hBound (n : ℕ) : dist (P n) p ≤ Cx / (↑(n + 1) : ℝ) + Cy / (↑(n + 1) : ℝ) := by
      simpa only [P, Real.dist_eq] using hp (n + 1) (n + 1) (Nat.succ_pos _) (Nat.succ_pos _)
    exact squeeze_zero (fun _ => dist_nonneg) hBound hErr
  have hNorm (x : ℝ) : x * x * 4 = (2 * x) * (2 * x) := by ring
  refine ⟨p / 4, ?_⟩
  simpa only [P, L, mw_stag_rectangle_log, mw_stag_twice_succ_ne, mw_stag_even_twice,
    dite_false, dite_true, mwFiniteRangePressure, Fintype.card_prod, ZMod.card, Nat.cast_mul,
    Nat.cast_ofNat, div_div, hNorm, mw_stag_rectangle_profile_diag, mwFiniteRangeSquareShift]
    using hLimit.div_const 4
/-- The actual even-ring staggered pressure has zero derivative at zero field. -/
theorem mw_even_ring_staggered_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1))) a => x + (r a : ZMod (2 * (n + 1)))) J
      (mwEvenRingSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  classical
  choose P hP using (fun b => mw_even_ring_staggered_pressure_exists q J r β b)
  let N (n : ℕ) := 2 * n + 1
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => by dsimp [N]; omega) tendsto_id
  exact ⟨P, hP, mw_finite_range_ring_pressure_zero_derivative q J r N hN
    (fun n => mwEvenRingSign ⟨n + 1, rfl⟩)
    (fun n => (mw_even_checkerboard_signs (L := 2 * (n + 1)) ⟨n + 1, rfl⟩).1)
    β hβ P 1 (by norm_num) (fun b _ => hP b)⟩
/-- The actual even-square staggered pressure has zero derivative at zero field. -/
theorem mw_even_square_staggered_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) a =>
        mwFiniteRangeSquareShift (r a) x) J
      (mwEvenSquareSign ⟨n + 1, rfl⟩) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  classical
  choose P hP using (fun b => mw_even_square_staggered_pressure_exists q J r β b)
  let N (n : ℕ) := 2 * n + 1
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => by dsimp [N]; omega) tendsto_id
  exact ⟨P, hP, mw_finite_range_square_pressure_zero_derivative q J r N hN
    (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩)
    (fun n => (mw_even_checkerboard_signs (L := 2 * (n + 1)) ⟨n + 1, rfl⟩).2.2.1)
    β hβ P 1 (by norm_num) (fun b _ => hP b)⟩

end Coelestis.CriticalPhenomena
