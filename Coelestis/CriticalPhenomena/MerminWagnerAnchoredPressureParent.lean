import Coelestis.CriticalPhenomena.MerminWagnerRectangleVectorParent

/-!
# CP-11 · Anchored alternating sources at arbitrary side lengths

The source is the parity of the integer representatives. Its restriction
to the initial block agrees with the source on that block. Padding a positive
side by at most one site or one strip to reach an even period changes the
pressure by a vanishing seam-and-strip cost. Odd periodic boxes are used
only as reference Hamiltonians.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- The anchored alternating source in representatives from zero to the
period minus one. -/
def mwAnchoredRingSign {m : ℕ} (x : ZMod m) : ℝ :=
  if (x.val : ZMod 2) = 0 then 1 else -1

/-- The checkerboard source in the anchored integer representatives of a rectangle. -/
def mwAnchoredRectangleSign {m n : ℕ} (x : ZMod m × ZMod n) : ℝ :=
  if (x.1.val : ZMod 2) + (x.2.val : ZMod 2) = 0 then 1 else -1

private theorem mw_odd_site_norm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (a : Fin 3) (x : V) :
    ‖mwCartesianSite q a x‖ ≤ Real.sqrt (mwHigherSpinCasimir q) := by
  classical
  let σ (y : V) : ℝ := if y = x then 1 else 0
  have hs : mwCartesianObservable q σ a = mwCartesianSite q a x := by
    unfold mwCartesianObservable
    rw [Finset.sum_eq_single x]
    · simp [σ]
    · intro y _ hy
      simp [σ, hy]
    · simp
  have hs₁ : ∑ y, |σ y| = 1 := by
    rw [Finset.sum_eq_single x]
    · simp [σ]
    · intro y _ hy
      simp [σ, hy]
    · simp
  simpa only [hs, hs₁, mul_one] using mw_cartesian_observable_norm_bound q σ a

/-- A single isotropic spin bond has a uniform Euclidean operator norm bound. -/
theorem mw_open_bond_operator_norm_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (x y : V) : ‖mwOpenBoundaryBond q x y‖ ≤ 3 * mwHigherSpinCasimir q := by
  let C := mwHigherSpinCasimir q
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
  have hP (a : Fin 3) : ‖mwCartesianSite q a x * mwCartesianSite q a y‖ ≤ C := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (mw_odd_site_norm q a x) (mw_odd_site_norm q a y)
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by rw [← sq, Real.sq_sqrt hC])
  change ‖mwCartesianSite q 0 x * mwCartesianSite q 0 y +
    mwCartesianSite q 1 x * mwCartesianSite q 1 y + mwCartesianSite q 2 x * mwCartesianSite q 2 y‖ ≤ 3 * C
  exact (norm_add_le _ _).trans (by
    linarith only [norm_add_le (mwCartesianSite q 0 x * mwCartesianSite q 0 y)
      (mwCartesianSite q 1 x * mwCartesianSite q 1 y), hP 0, hP 1, hP 2])

private noncomputable def mw_odd_energy_cost {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (b : ℝ) : ℝ :=
  (3 * mwHigherSpinCasimir q) * ∑ a, |J a| +
    |b| * Real.sqrt (mwHigherSpinCasimir q)

private noncomputable def mw_odd_volume_cost {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (β b : ℝ) : ℝ :=
  |Real.log (q + 1 : ℝ)| + |β| * mw_odd_energy_cost q J b

private theorem mw_odd_hamiltonian_norm {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype D] (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    (hσ : ∀ x, |σ x| ≤ 1) (b : ℝ) :
    ‖mwFiniteRangeHamiltonian q s J σ b‖ ≤ mw_odd_energy_cost q J b * (Fintype.card V : ℝ) := by
  let E := -(∑ x : V, ∑ a, (J a : ℂ) • mwOpenBoundaryBond q x (s x a))
  let T := mwCartesianObservable q σ 2
  have he : mwFiniteRangeHamiltonian q s J σ b = E - (b : ℂ) • T := by
    unfold mwFiniteRangeHamiltonian mwWeightedSignedHamiltonian
    dsimp only [E, T, mwCartesianObservable]
    simp only [Fintype.sum_prod_type, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum,
      Complex.ofReal_mul, smul_smul, sub_eq_add_neg]
    rfl
  have hE : ‖E‖ ≤ ((3 * mwHigherSpinCasimir q) * ∑ a, |J a|) * (Fintype.card V : ℝ) := by
    let C := 3 * mwHigherSpinCasimir q
    change ‖-(∑ x : V, ∑ a, (J a : ℂ) • mwOpenBoundaryBond q x (s x a))‖ ≤ _
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : V, C * ∑ a, |J a| := by
        apply Finset.sum_le_sum
        intro x _
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm C]
          exact mul_le_mul_of_nonneg_left (mw_open_bond_operator_norm_bound q x (s x a)) (abs_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hT : ‖T‖ ≤ Real.sqrt (mwHigherSpinCasimir q) * (Fintype.card V : ℝ) := by
    refine (mw_cartesian_observable_norm_bound q σ 2).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    simpa using (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => hσ x)
  rw [he, mw_odd_energy_cost, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hE ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)

private theorem mw_odd_partition_abs_bound {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype D] (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    (hσ : ∀ x, |σ x| ≤ 1) (β b : ℝ) :
    |Real.log (mwQuantumPartition (mw_finite_range_hermitian q s J σ b) β)| ≤
      mw_odd_volume_cost q J β b * (Fintype.card V : ℝ) := by
  let h0 : (0 : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hZ : Real.log (mwQuantumPartition h0 β) = (Fintype.card V : ℝ) * Real.log (q + 1 : ℝ) := by
    have hz : mwQuantumPartition h0 β = (Fintype.card (V → Fin (q + 1)) : ℝ) := by
      rw [← Complex.ofReal_inj, mw_quantum_partition_eq_trace_exp]
      simp [Matrix.trace_one]
    rw [hz, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_succ, Real.log_pow]
  have h := mw_log_partition_opNorm_bound (mw_finite_range_hermitian q s J σ b) h0 β
  simp only [sub_zero] at h
  let z := Real.log (mwQuantumPartition (mw_finite_range_hermitian q s J σ b) β)
  let z0 := Real.log (mwQuantumPartition h0 β)
  have hz0 : |z0| = |Real.log (q + 1 : ℝ)| * (Fintype.card V : ℝ) := by
    dsimp only [z0]
    rw [hZ, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  change |z| ≤ _
  have ht := abs_add_le (z - z0) z0
  rw [sub_add_cancel, hz0] at ht
  refine ht.trans ?_
  unfold mw_odd_volume_cost
  rw [add_mul, mul_assoc, add_comm]
  have hDiff : |z - z0| ≤ |β| * (mw_odd_energy_cost q J b * (Fintype.card V : ℝ)) :=
    h.trans (mul_le_mul_of_nonneg_left (mw_odd_hamiltonian_norm q s J σ hσ b) (abs_nonneg _))
  exact add_le_add_right hDiff _

private theorem mw_odd_normalized_pad (z g C M m w : ℝ) (hm : 0 < m) (hw : 0 < w)
    (hDiff : |z - g| ≤ (C + M) * w) (hSmall : |g| ≤ M * (m * w)) :
    |z / ((m + 1) * w) - g / (m * w)| ≤ (C + 2 * M) / (m + 1) := by
  have hDen : 0 < (m + 1) * w := by positivity
  have hMag : |g / m| ≤ M * w := by
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    simpa only [mul_assoc, mul_comm w m] using hSmall
  have he : z / ((m + 1) * w) - g / (m * w) =
      ((z - g) - g / m) / ((m + 1) * w) := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  have hUpper := (abs_sub (z - g) (g / m)).trans (add_le_add hDiff hMag)
  convert hUpper using 1
  field_simp
  ring

private def mw_odd_join (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m + n)] :
    ZMod m ⊕ ZMod n ≃ ZMod (m + n) :=
  (((ZMod.finEquiv m).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
    finSumFinEquiv).trans (ZMod.finEquiv (m + n)).toEquiv

private theorem mw_odd_fin_equiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem mw_odd_fin_equiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  simpa only [RingEquiv.apply_symm_apply] using
    (mw_odd_fin_equiv_val ((ZMod.finEquiv n).symm x)).symm

private theorem mw_odd_join_left_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod m) :
    (mw_odd_join m n (Sum.inl x)).val = x.val := by
  simp [mw_odd_join, mw_odd_fin_equiv_val, finSumFinEquiv_apply_left, mw_odd_fin_equiv_symm_val]

private theorem mw_odd_join_right_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod n) :
    (mw_odd_join m n (Sum.inr x)).val = m + x.val := by
  simp [mw_odd_join, mw_odd_fin_equiv_val, finSumFinEquiv_apply_right, mw_odd_fin_equiv_symm_val]

private theorem mw_odd_zmod_step_val {n : ℕ} [NeZero n] (x : ZMod n) (r : ℤ)
    (hLo : 0 ≤ (x.val : ℤ) + r) (hHi : (x.val : ℤ) + r < (n : ℤ)) :
    ((x + (r : ZMod n)).val : ℤ) = (x.val : ℤ) + r := by
  have he : x + (r : ZMod n) = (((x.val : ℤ) + r : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [he, ZMod.val_intCast, Int.emod_eq_of_lt hLo hHi]

private theorem mw_odd_local_bad_count (n : ℕ) [NeZero n] (r : ℤ) :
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

private theorem mw_odd_changed_target_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (r : ℤ) :
    let e := mw_odd_join m n
    (Finset.univ.filter (fun x : ZMod (m + n) =>
      x + (r : ZMod (m + n)) ≠ e (Sum.map (fun u => u + (r : ZMod m))
        (fun v => v + (r : ZMod n)) (e.symm x)))).card ≤ 2 * r.natAbs := by
  classical
  let e := mw_odd_join m n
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
    have hv : (e (Sum.inl x)).val = x.val := mw_odd_join_left_val x
    have hFull := mw_odd_zmod_step_val (e (Sum.inl x)) r
      (by rw [hv]; exact hl) (by rw [hv]; omega)
    have hTarget : (e (Sum.inl (x + (r : ZMod m)))).val = (x + (r : ZMod m)).val :=
      mw_odd_join_left_val _
    rw [hFull, hv, hTarget, mw_odd_zmod_step_val x r hl hh]
  have hRight (x : ZMod n) (hx : bad (e (Sum.inr x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    rw [Equiv.symm_apply_apply, Sum.map_inr]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inr x)).val = m + x.val := mw_odd_join_right_val x
    have hFull := mw_odd_zmod_step_val (e (Sum.inr x)) r
      (by rw [hv]; omega) (by rw [hv]; omega)
    have hTarget : (e (Sum.inr (x + (r : ZMod n)))).val = m + (x + (r : ZMod n)).val :=
      mw_odd_join_right_val _
    rw [hFull, hv, hTarget]
    push_cast
    rw [mw_odd_zmod_step_val x r hl hh]
    ring
  change (Finset.univ.filter bad).card ≤ _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_sum_type]
  have hL : (∑ x : ZMod m, G (e (Sum.inl x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod m, G (e (Sum.inl x))) ≤
      (Finset.univ.filter (fun x : ZMod m =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)))).card from ?_).trans
        (mw_odd_local_bad_count m r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inl x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hLeft x hx), le_refl]
      · simp [G, hx]
  have hR : (∑ x : ZMod n, G (e (Sum.inr x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod n, G (e (Sum.inr x))) ≤
      (Finset.univ.filter (fun x : ZMod n =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card from ?_).trans
        (mw_odd_local_bad_count n r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inr x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hRight x hx), le_refl]
      · simp [G, hx]
  omega

private def mw_odd_transport_shift {A W V D : Type*} [Add A] (e : A × W ≃ V)
    (d : D → A) (s : W → D → W) (x : V) (a : D) : V :=
  e ((e.symm x).1 + d a, s (e.symm x).2 a)

private def mw_odd_cut_equiv {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) : V₁ ⊕ V₂ ≃ V :=
  (e₁.symm.sumCongr e₂.symm).trans
    ((Equiv.sumProdDistrib A B W).symm.trans ((join.prodCongr (Equiv.refl W)).trans e))

private theorem mw_odd_cut_equiv_left {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : A) (y : W) :
    mw_odd_cut_equiv join e e₁ e₂ (Sum.inl (e₁ (x, y))) = e (join (Sum.inl x), y) := by
  simp [mw_odd_cut_equiv]

private theorem mw_odd_cut_equiv_right {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : B) (y : W) :
    mw_odd_cut_equiv join e e₁ e₂ (Sum.inr (e₂ (x, y))) = e (join (Sum.inr x), y) := by
  simp [mw_odd_cut_equiv]

private theorem mw_odd_retarget_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ D : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (r : D → ℤ) (s : W → D → W) (a : D) :
    let join := mw_odd_join m n
    let cut := mw_odd_cut_equiv join e e₁ e₂
    let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_odd_transport_shift e₂ (fun d => (r d : ZMod n)) s
    (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤
      (2 * (r a).natAbs) * Fintype.card W := by
  classical
  let join := mw_odd_join m n
  let cut := mw_odd_cut_equiv join e e₁ e₂
  let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_odd_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let bad (x : ZMod (m + n)) := x + (r a : ZMod (m + n)) ≠
    join (Sum.map (fun u => u + (r a : ZMod m)) (fun v => v + (r a : ZMod n)) (join.symm x))
  have h (x : ZMod (m + n)) (y : W) :
      full (e (x,y)) a ≠ mwSplitRingShift cut left right (e (x,y)) a ↔ bad x := by
    obtain ⟨z, rfl⟩ := join.surjective x
    cases z with
    | inl x =>
      have he := mw_odd_cut_equiv_left join e e₁ e₂ x y
      change cut (Sum.inl (e₁ (x,y))) = e (join (Sum.inl x), y) at he
      have hs : cut.symm (e (join (Sum.inl x), y)) = Sum.inl (e₁ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inl, full, left,
        mw_odd_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inl x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inl (e₁ (x + (r a : ZMod m), s y a))) ↔ bad (join (Sum.inl x))
      rw [mw_odd_cut_equiv_left join e e₁ e₂]
      simp [bad]
    | inr x =>
      have he := mw_odd_cut_equiv_right join e e₁ e₂ x y
      change cut (Sum.inr (e₂ (x,y))) = e (join (Sum.inr x), y) at he
      have hs : cut.symm (e (join (Sum.inr x), y)) = Sum.inr (e₂ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inr, full, right,
        mw_odd_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inr x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inr (e₂ (x + (r a : ZMod n), s y a))) ↔ bad (join (Sum.inr x))
      rw [mw_odd_cut_equiv_right join e e₁ e₂]
      simp [bad]
  change (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤ _
  have hc := mw_odd_changed_target_count (m := m) (n := n) (r a)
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

private theorem mw_odd_cut_log_bound {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type} {D : Type*} [Fintype W] [Fintype D]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (s : W → D → W) (σ : V → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ)
    (h₁ : ∀ x, σ ((mw_odd_cut_equiv (mw_odd_join m n) e e₁ e₂) (Sum.inl x)) = σ₁ x)
    (h₂ : ∀ x, σ ((mw_odd_cut_equiv (mw_odd_join m n) e e₁ e₂) (Sum.inr x)) = σ₂ x)
    (β b : ℝ) :
    let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_odd_transport_shift e₂ (fun d => (r d : ZMod n)) s
    let logZ {X : Type} [Fintype X] [DecidableEq X] (shift : X → D → X) (profile : X → ℝ) :=
      Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J profile b) β)
    |logZ full σ - (logZ left σ₁ + logZ right σ₂)| ≤
      mwPeriodicRectangleSeamCost q J r β * (Fintype.card W : ℝ) := by
  let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_odd_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let split := mwSplitRingShift (mw_odd_cut_equiv (mw_odd_join m n) e e₁ e₂) left right
  have hFactor := mw_signed_split_partition (mw_odd_cut_equiv (mw_odd_join m n) e e₁ e₂)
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
  exact_mod_cast mw_odd_retarget_count e e₁ e₂ r s a

private def mw_odd_profile {m : ℕ} {W V : Type*} (e : ZMod m × W ≃ V)
    (χ : W → ZMod 2) (x : V) : ℝ :=
  if ((e.symm x).1.val : ZMod 2) + χ (e.symm x).2 = 0 then 1 else -1

private theorem mw_odd_profile_abs {m : ℕ} {W V : Type*} (e : ZMod m × W ≃ V)
    (χ : W → ZMod 2) (x : V) : |mw_odd_profile e χ x| ≤ 1 := by
  unfold mw_odd_profile
  split_ifs <;> norm_num

private theorem mw_odd_left_profile {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type*} (e : ZMod (m + n) × W ≃ V)
    (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (χ : W → ZMod 2) (x : V₁) :
    mw_odd_profile e χ (mw_odd_cut_equiv (mw_odd_join m n) e e₁ e₂ (Sum.inl x)) =
      mw_odd_profile e₁ χ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e₁.surjective x
  simp only [mw_odd_cut_equiv_left, mw_odd_profile, Equiv.symm_apply_apply, mw_odd_join_left_val]

private theorem mw_odd_pad_compare {m : ℕ} [NeZero m] [NeZero (m + 1)]
    {W V V₁ V₂ : Type} {D : Type*} [Fintype W] [Nonempty W] [Fintype D]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (e : ZMod (m + 1) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod 1 × W ≃ V₂)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (s : W → D → W) (χ : W → ZMod 2) (β b : ℝ) :
    let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + 1))) s
    let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
    |mwFiniteRangePressure q full J (mw_odd_profile e χ) β b -
      mwFiniteRangePressure q left J (mw_odd_profile e₁ χ) β b| ≤
        (mwPeriodicRectangleSeamCost q J r β + 2 * mw_odd_volume_cost q J β b) / (m + 1 : ℝ) := by
  let full := mw_odd_transport_shift e (fun d => (r d : ZMod (m + 1))) s
  let left := mw_odd_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_odd_transport_shift e₂ (fun d => (r d : ZMod 1)) s
  let σ := mw_odd_profile e χ
  let σ₁ := mw_odd_profile e₁ χ
  let σ₂ := fun y => σ (mw_odd_cut_equiv (mw_odd_join m 1) e e₁ e₂ (Sum.inr y))
  let C := mwPeriodicRectangleSeamCost q J r β
  let M := mw_odd_volume_cost q J β b
  let z := Real.log (mwQuantumPartition (mw_finite_range_hermitian q full J σ b) β)
  let g := Real.log (mwQuantumPartition (mw_finite_range_hermitian q left J σ₁ b) β)
  let a := Real.log (mwQuantumPartition (mw_finite_range_hermitian q right J σ₂ b) β)
  let w := (Fintype.card W : ℝ)
  have hSplit : |z - (g + a)| ≤ C * w := mw_odd_cut_log_bound e e₁ e₂ q J r s σ σ₁ σ₂
    (mw_odd_left_profile e e₁ e₂ χ) (fun _ => rfl) β b
  have hv : (Fintype.card V : ℝ) = (m + 1 : ℝ) * w := by
    have h := Fintype.card_congr e.symm
    simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_succ, w] using
      congrArg (fun k : ℕ => (k : ℝ)) h
  have hv₁ : (Fintype.card V₁ : ℝ) = (m : ℝ) * w := by
    have h := Fintype.card_congr e₁.symm
    simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, w] using
      congrArg (fun k : ℕ => (k : ℝ)) h
  have hv₂ : (Fintype.card V₂ : ℝ) = w := by
    have h := Fintype.card_congr e₂.symm
    simpa only [Fintype.card_prod, ZMod.card, one_mul, w] using
      congrArg (fun k : ℕ => (k : ℝ)) h
  have ha : |a| ≤ M * w := by
    rw [← hv₂]
    exact mw_odd_partition_abs_bound q right J σ₂ (fun _ => mw_odd_profile_abs e χ _) β b
  have hg : |g| ≤ M * ((m : ℝ) * w) := by
    rw [← hv₁]
    exact mw_odd_partition_abs_bound q left J σ₁ (mw_odd_profile_abs e₁ χ) β b
  have hDiff : |z - g| ≤ (C + M) * w := by
    rw [show z - g = (z - (g + a)) + a by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hSplit ha)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hw : 0 < w := by dsimp [w]; positivity
  change |z / (Fintype.card V : ℝ) - g / (Fintype.card V₁ : ℝ)| ≤ _
  rw [hv, hv₁]
  exact mw_odd_normalized_pad z g C M m w hm hw hDiff hg

set_option maxHeartbeats 700000 in
private theorem mw_odd_ring_adjacent {D : Type*} [Fintype D] (m : ℕ) [NeZero m]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    |mwFiniteRangePressure q (fun (x : ZMod (m + 1)) a => x + (r a : ZMod (m + 1)))
      J mwAnchoredRingSign β b -
      mwFiniteRangePressure q (fun (x : ZMod m) a => x + (r a : ZMod m)) J mwAnchoredRingSign β b| ≤
        (mwPeriodicRectangleSeamCost q J r β + 2 * mw_odd_volume_cost q J β b) / (m + 1 : ℝ) := by
  let e := Equiv.prodUnique (ZMod (m + 1)) PUnit
  let e₁ := Equiv.prodUnique (ZMod m) PUnit
  let e₂ := Equiv.prodUnique (ZMod 1) PUnit
  have h := mw_odd_pad_compare e e₁ e₂ q J r (fun (_ : PUnit) _ => PUnit.unit) (fun _ => 0) β b
  have hProfile (n : ℕ) : mw_odd_profile (Equiv.prodUnique (ZMod n) PUnit) (fun _ => 0) =
      mwAnchoredRingSign := by
    funext x
    simp only [mw_odd_profile, Equiv.prodUnique_symm_apply, add_zero, mwAnchoredRingSign]
  have hShift (u : ℕ) :
      mw_odd_transport_shift (Equiv.prodUnique (ZMod u) PUnit)
        (fun a => (r a : ZMod u)) (fun (_ : PUnit) _ => PUnit.unit) =
        (fun (x : ZMod u) a => x + (r a : ZMod u)) := rfl
  dsimp only [e, e₁] at h
  rw [hShift, hShift, hProfile, hProfile] at h
  exact h

private theorem mw_odd_rectangle_adjacent {D : Type*} [Fintype D] (m n : ℕ) [NeZero m] [NeZero n]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    |mwFiniteRangePressure q (fun (x : ZMod (m + 1) × ZMod n) a => mwFiniteRangeRectangleShift (r a) x)
      J mwAnchoredRectangleSign β b -
      mwFiniteRangePressure q (fun (x : ZMod m × ZMod n) a => mwFiniteRangeRectangleShift (r a) x)
      J mwAnchoredRectangleSign β b| ≤
        (mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β + 2 * mw_odd_volume_cost q J β b) /
          (m + 1 : ℝ) ∧
    |mwFiniteRangePressure q (fun (x : ZMod n × ZMod (m + 1)) a => mwFiniteRangeRectangleShift (r a) x)
      J mwAnchoredRectangleSign β b -
      mwFiniteRangePressure q (fun (x : ZMod n × ZMod m) a => mwFiniteRangeRectangleShift (r a) x)
      J mwAnchoredRectangleSign β b| ≤
        (mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β + 2 * mw_odd_volume_cost q J β b) /
          (m + 1 : ℝ) := by
  let e := Equiv.refl (ZMod (m + 1) × ZMod n)
  let e₁ := Equiv.refl (ZMod m × ZMod n)
  let e₂ := Equiv.refl (ZMod 1 × ZMod n)
  let f := Equiv.prodComm (ZMod (m + 1)) (ZMod n)
  let f₁ := Equiv.prodComm (ZMod m) (ZMod n)
  let f₂ := Equiv.prodComm (ZMod 1) (ZMod n)
  let χ (x : ZMod n) := (x.val : ZMod 2)
  have hx := mw_odd_pad_compare e e₁ e₂ q J (fun a => (r a).1)
    (fun (y : ZMod n) a => y + ((r a).2 : ZMod n)) χ β b
  have hy := mw_odd_pad_compare f f₁ f₂ q J (fun a => (r a).2)
    (fun (x : ZMod n) a => x + ((r a).1 : ZMod n)) χ β b
  have hX (u : ℕ) : mw_odd_profile (Equiv.refl (ZMod u × ZMod n)) χ =
      mwAnchoredRectangleSign := rfl
  have hY (u : ℕ) : mw_odd_profile (Equiv.prodComm (ZMod u) (ZMod n)) χ =
      mwAnchoredRectangleSign := by
    funext x
    change (if (x.2.val : ZMod 2) + (x.1.val : ZMod 2) = 0 then 1 else -1) = _
    rw [add_comm]
    rfl
  have hxShift (u : ℕ) :
      mw_odd_transport_shift (Equiv.refl (ZMod u × ZMod n))
        (fun a => ((r a).1 : ZMod u)) (fun y a => y + ((r a).2 : ZMod n)) =
        (fun (x : ZMod u × ZMod n) a => mwFiniteRangeRectangleShift (r a) x) := rfl
  have hyShift (u : ℕ) :
      mw_odd_transport_shift (Equiv.prodComm (ZMod u) (ZMod n))
        (fun a => ((r a).2 : ZMod u)) (fun x a => x + ((r a).1 : ZMod n)) =
        (fun (x : ZMod n × ZMod u) a => mwFiniteRangeRectangleShift (r a) x) := rfl
  dsimp only [e, e₁] at hx
  dsimp only [f, f₁] at hy
  rw [hxShift, hxShift, hX, hX] at hx
  rw [hyShift, hyShift, hY, hY] at hy
  exact ⟨hx, hy⟩

private theorem mw_odd_even_ring_profile {m : ℕ} [NeZero m] (hm : 2 ∣ m) :
    @mwAnchoredRingSign m = mwEvenRingSign hm := by
  funext x
  simp only [mwAnchoredRingSign, mwEvenRingSign, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem mw_odd_even_rectangle_profile {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 2 ∣ m) (hn : 2 ∣ n) :
    @mwAnchoredRectangleSign m n = mwEvenRectangleSign hm hn := by
  funext x
  simp only [mwAnchoredRectangleSign, mwEvenRectangleSign, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem mw_odd_half_diverges {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => L n / 2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [(tendsto_atTop.1 hL) (2 * k)] with n hn
  omega

private theorem mw_odd_pad_length (n : ℕ) : 2 * (n / 2 + 1) = (n + 1) + (n + 1) % 2 := by omega

private noncomputable def mw_odd_ring_pressure {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (m : ℕ) : ℝ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    mwFiniteRangePressure q (fun (x : ZMod m) a => x + (r a : ZMod m)) J mwAnchoredRingSign β b

private noncomputable def mw_odd_rectangle_pressure {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (m n : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    mwFiniteRangePressure q (fun (x : ZMod m × ZMod n) a => mwFiniteRangeRectangleShift (r a) x)
      J mwAnchoredRectangleSign β b

private theorem mw_odd_cost_nonneg {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    0 ≤ mwPeriodicRectangleSeamCost q J r β + 2 * mw_odd_volume_cost q J β b := by
  unfold mwPeriodicRectangleSeamCost mw_odd_volume_cost mw_odd_energy_cost mwHigherSpinCasimir
  positivity

private theorem mw_odd_pad_diff (P : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (adj : ∀ m : ℕ, 0 < m → |P (m + 1) - P m| ≤ C / (m + 1 : ℝ))
    (L : ℕ) : |P (2 * (L / 2 + 1)) - P (L + 1)| ≤ C / (↑(L + 1) + 1 : ℝ) := by
  rw [mw_odd_pad_length]
  rcases Nat.mod_two_eq_zero_or_one (L + 1) with h | h
  · rw [h, add_zero, sub_self, abs_zero]
    positivity
  · rw [h]
    exact adj (L + 1) (Nat.succ_pos _)

private theorem mw_odd_reciprocal (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (C : ℝ) :
    Tendsto (fun n => C / (↑(L n + 1) + 1 : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp
    ((tendsto_add_atTop_nat 1).comp ((tendsto_add_atTop_nat 1).comp hL))
  change Tendsto (fun n => C / (↑((L n + 1) + 1) : ℝ)) atTop (𝓝 0) at h
  simpa only [Nat.cast_succ] using h

/-- The fixed anchored alternating pressure on periods of arbitrary parity
agrees with the even-ring pressure and has derivative zero at zero field. -/
theorem mw_anchored_ring_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L : ℕ → ℕ), Tendsto L atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1)) a => x + (r a : ZMod (L n + 1)))
          J mwAnchoredRingSign β b) atTop (𝓝 (F b)) := by
  obtain ⟨F, hF, hZero⟩ := mw_even_ring_staggered_pressure_zero_field q J r β hβ
  refine ⟨F, hZero, fun b L hL => ?_⟩
  let P := mw_odd_ring_pressure q J r β b
  let C := mwPeriodicRectangleSeamCost q J r β + 2 * mw_odd_volume_cost q J β b
  have hAdj (m : ℕ) (hm : 0 < m) : |P (m + 1) - P m| ≤ C / (m + 1 : ℝ) := by
    have : NeZero m := ⟨hm.ne'⟩
    simpa only [P, C, mw_odd_ring_pressure, dite_eq_right hm.ne',
      dite_eq_right (Nat.succ_ne_zero m)] using mw_odd_ring_adjacent m q J r β b
  have hPad : Tendsto (fun n => P (2 * (L n / 2 + 1))) atTop (𝓝 (F b)) := by
    have h := (hF b).comp (mw_odd_half_diverges hL)
    have hEven (n : ℕ) : @mwAnchoredRingSign (2 * (L n / 2 + 1)) = mwEvenRingSign ⟨L n / 2 + 1, rfl⟩ :=
      mw_odd_even_ring_profile _
    have hNe (n : ℕ) : 2 * (L n / 2 + 1) ≠ 0 := by omega
    change Tendsto (fun n => mwFiniteRangePressure q
      (fun (x : ZMod (2 * (L n / 2 + 1))) a => x + (r a : ZMod (2 * (L n / 2 + 1))))
      J (mwEvenRingSign ⟨L n / 2 + 1, rfl⟩) β b) atTop (𝓝 (F b)) at h
    simpa only [P, mw_odd_ring_pressure, hNe, dite_false, hEven] using h
  have hErr : Tendsto (fun n => P (2 * (L n / 2 + 1)) - P (L n + 1)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun n => mw_odd_pad_diff P C (mw_odd_cost_nonneg q J r β b) hAdj (L n))
      (mw_odd_reciprocal L hL C)
  have hp : Tendsto (fun n => P (L n + 1)) atTop (𝓝 (F b)) := by
    simpa only [sub_sub_cancel, sub_zero] using hPad.sub hErr
  simpa only [P, mw_odd_ring_pressure, Nat.succ_ne_zero, dite_false] using hp

/-- The fixed anchored checkerboard pressure on rectangles of arbitrary
parities agrees with the even-rectangle pressure along independently
diverging sides and has derivative zero at zero field. -/
theorem mw_anchored_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1) × ZMod (W n + 1)) a => mwFiniteRangeRectangleShift (r a) x)
          J mwAnchoredRectangleSign β b) atTop (𝓝 (F b)) := by
  obtain ⟨F, hZero, hF⟩ := mw_staggered_rectangle_pressure_zero_field q J r β hβ
  refine ⟨F, hZero, fun b L W hL hW => ?_⟩
  let P := mw_odd_rectangle_pressure q J r β b
  let Cx := mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β + 2 * mw_odd_volume_cost q J β b
  let Cy := mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β + 2 * mw_odd_volume_cost q J β b
  have hx (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      |P (m + 1) n - P m n| ≤ Cx / (m + 1 : ℝ) := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    simpa only [P, Cx, mw_odd_rectangle_pressure, dite_eq_right hm.ne', dite_eq_right hn.ne',
      dite_eq_right (Nat.succ_ne_zero m)] using (mw_odd_rectangle_adjacent m n q J r β b).1
  have hy (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      |P m (n + 1) - P m n| ≤ Cy / (n + 1 : ℝ) := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    simpa only [P, Cy, mw_odd_rectangle_pressure, dite_eq_right hm.ne', dite_eq_right hn.ne',
      dite_eq_right (Nat.succ_ne_zero n)] using (mw_odd_rectangle_adjacent n m q J r β b).2
  let X (n : ℕ) := 2 * (L n / 2 + 1)
  let Y (n : ℕ) := 2 * (W n / 2 + 1)
  have hX (n : ℕ) : X n ≠ 0 := by dsimp [X]; omega
  have hY (n : ℕ) : Y n ≠ 0 := by dsimp [Y]; omega
  have hPad : Tendsto (fun n => P (X n) (Y n)) atTop (𝓝 (F b)) := by
    have h := hF b (fun n => L n / 2) (fun n => W n / 2) (mw_odd_half_diverges hL) (mw_odd_half_diverges hW)
    simpa only [P, X, Y, mw_odd_rectangle_pressure, dite_eq_right (hX _), dite_eq_right (hY _),
      mw_odd_even_rectangle_profile (dvd_mul_right 2 (L _ / 2 + 1)) (dvd_mul_right 2 (W _ / 2 + 1))] using h
  have hErr : Tendsto (fun n => P (X n) (Y n) - P (L n + 1) (W n + 1)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero (fun _ => abs_nonneg _)
      (g := fun n => Cy / (↑(W n + 1) + 1 : ℝ) + Cx / (↑(L n + 1) + 1 : ℝ)) ?_ ?_
    · intro n
      have h₁ := mw_odd_pad_diff (P (X n)) Cy (mw_odd_cost_nonneg q J _ β b)
        (fun m hm => hy (X n) m (Nat.pos_of_ne_zero (hX n)) hm) (W n)
      have h₂ := mw_odd_pad_diff (fun m => P m (W n + 1)) Cx (mw_odd_cost_nonneg q J _ β b)
        (fun m hm => hx m (W n + 1) hm (Nat.succ_pos _)) (L n)
      rw [show P (X n) (Y n) - P (L n + 1) (W n + 1) =
        (P (X n) (Y n) - P (X n) (W n + 1)) + (P (X n) (W n + 1) - P (L n + 1) (W n + 1)) by ring]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    · simpa only [add_zero] using (mw_odd_reciprocal W hW Cy).add (mw_odd_reciprocal L hL Cx)
  have hp : Tendsto (fun n => P (L n + 1) (W n + 1)) atTop (𝓝 (F b)) := by
    simpa only [sub_sub_cancel, sub_zero] using hPad.sub hErr
  simpa only [P, mw_odd_rectangle_pressure, Nat.succ_ne_zero, dite_false] using hp

end Coelestis.CriticalPhenomena
