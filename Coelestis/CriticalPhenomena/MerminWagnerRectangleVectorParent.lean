import Coelestis.CriticalPhenomena.MerminWagnerVectorResponseParent

/-!
# CP-11 · Shape-independent rectangular vector magnetization

A pressure error controlled separately by the reciprocals of the two sides
identifies the rectangular limit with the diagonal square-torus limit.
For checkerboard fields the cuts are even, so both fragments inherit the
same signed source. The general vector response then applies when both
sides independently diverge.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- A weighted displacement on a rectangle with two independent periods. -/
def mwFiniteRangeRectangleShift {m n : ℕ} (r : ℤ × ℤ) (x : ZMod m × ZMod n) :
    ZMod m × ZMod n :=
  (x.1 + (r.1 : ZMod m), x.2 + (r.2 : ZMod n))

/-- Checkerboard parity on a periodic rectangle with two even periods. -/
def mwEvenRectangleSign {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n)
    (x : ZMod m × ZMod n) : ℝ :=
  if ZMod.castHom hm (ZMod 2) x.1 + ZMod.castHom hn (ZMod 2) x.2 = 0 then 1 else -1

private def mw_rectvec_join (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m + n)] :
    ZMod m ⊕ ZMod n ≃ ZMod (m + n) :=
  (((ZMod.finEquiv m).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
    finSumFinEquiv).trans (ZMod.finEquiv (m + n)).toEquiv

private theorem mw_rectvec_fin_equiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem mw_rectvec_fin_equiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  simpa only [RingEquiv.apply_symm_apply] using
    (mw_rectvec_fin_equiv_val ((ZMod.finEquiv n).symm x)).symm

private theorem mw_rectvec_join_left_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod m) :
    (mw_rectvec_join m n (Sum.inl x)).val = x.val := by
  simp [mw_rectvec_join, mw_rectvec_fin_equiv_val, finSumFinEquiv_apply_left, mw_rectvec_fin_equiv_symm_val]

private theorem mw_rectvec_join_right_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod n) :
    (mw_rectvec_join m n (Sum.inr x)).val = m + x.val := by
  simp [mw_rectvec_join, mw_rectvec_fin_equiv_val, finSumFinEquiv_apply_right, mw_rectvec_fin_equiv_symm_val]

private theorem mw_rectvec_zmod_step_val {n : ℕ} [NeZero n] (x : ZMod n) (r : ℤ)
    (hLo : 0 ≤ (x.val : ℤ) + r) (hHi : (x.val : ℤ) + r < (n : ℤ)) :
    ((x + (r : ZMod n)).val : ℤ) = (x.val : ℤ) + r := by
  have he : x + (r : ZMod n) = (((x.val : ℤ) + r : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [he, ZMod.val_intCast, Int.emod_eq_of_lt hLo hHi]

private theorem mw_rectvec_local_bad_count (n : ℕ) [NeZero n] (r : ℤ) :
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

private theorem mw_rectvec_changed_target_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (r : ℤ) :
    let e := mw_rectvec_join m n
    (Finset.univ.filter (fun x : ZMod (m + n) =>
      x + (r : ZMod (m + n)) ≠ e (Sum.map (fun u => u + (r : ZMod m))
        (fun v => v + (r : ZMod n)) (e.symm x)))).card ≤ 2 * r.natAbs := by
  classical
  let e := mw_rectvec_join m n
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
    have hv : (e (Sum.inl x)).val = x.val := mw_rectvec_join_left_val x
    have hFull := mw_rectvec_zmod_step_val (e (Sum.inl x)) r
      (by rw [hv]; exact hl) (by rw [hv]; omega)
    have hTarget : (e (Sum.inl (x + (r : ZMod m)))).val = (x + (r : ZMod m)).val :=
      mw_rectvec_join_left_val _
    rw [hFull, hv, hTarget, mw_rectvec_zmod_step_val x r hl hh]
  have hRight (x : ZMod n) (hx : bad (e (Sum.inr x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    rw [Equiv.symm_apply_apply, Sum.map_inr]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inr x)).val = m + x.val := mw_rectvec_join_right_val x
    have hFull := mw_rectvec_zmod_step_val (e (Sum.inr x)) r
      (by rw [hv]; omega) (by rw [hv]; omega)
    have hTarget : (e (Sum.inr (x + (r : ZMod n)))).val = m + (x + (r : ZMod n)).val :=
      mw_rectvec_join_right_val _
    rw [hFull, hv, hTarget]
    push_cast
    rw [mw_rectvec_zmod_step_val x r hl hh]
    ring
  change (Finset.univ.filter bad).card ≤ _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_sum_type]
  have hL : (∑ x : ZMod m, G (e (Sum.inl x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod m, G (e (Sum.inl x))) ≤
      (Finset.univ.filter (fun x : ZMod m =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)))).card from ?_).trans
        (mw_rectvec_local_bad_count m r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inl x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hLeft x hx), le_refl]
      · simp [G, hx]
  have hR : (∑ x : ZMod n, G (e (Sum.inr x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod n, G (e (Sum.inr x))) ≤
      (Finset.univ.filter (fun x : ZMod n =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card from ?_).trans
        (mw_rectvec_local_bad_count n r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inr x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hRight x hx), le_refl]
      · simp [G, hx]
  omega

private def mw_rectvec_transport_shift {A W V D : Type*} [Add A] (e : A × W ≃ V)
    (d : D → A) (s : W → D → W) (x : V) (a : D) : V :=
  e ((e.symm x).1 + d a, s (e.symm x).2 a)

private def mw_rectvec_cut_equiv {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) : V₁ ⊕ V₂ ≃ V :=
  (e₁.symm.sumCongr e₂.symm).trans
    ((Equiv.sumProdDistrib A B W).symm.trans ((join.prodCongr (Equiv.refl W)).trans e))

private theorem mw_rectvec_cut_equiv_left {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : A) (y : W) :
    mw_rectvec_cut_equiv join e e₁ e₂ (Sum.inl (e₁ (x, y))) = e (join (Sum.inl x), y) := by
  simp [mw_rectvec_cut_equiv]

private theorem mw_rectvec_cut_equiv_right {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : B) (y : W) :
    mw_rectvec_cut_equiv join e e₁ e₂ (Sum.inr (e₂ (x, y))) = e (join (Sum.inr x), y) := by
  simp [mw_rectvec_cut_equiv]

private theorem mw_rectvec_retarget_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ D : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (r : D → ℤ) (s : W → D → W) (a : D) :
    let join := mw_rectvec_join m n
    let cut := mw_rectvec_cut_equiv join e e₁ e₂
    let full := mw_rectvec_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_rectvec_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_rectvec_transport_shift e₂ (fun d => (r d : ZMod n)) s
    (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤
      (2 * (r a).natAbs) * Fintype.card W := by
  classical
  let join := mw_rectvec_join m n
  let cut := mw_rectvec_cut_equiv join e e₁ e₂
  let full := mw_rectvec_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_rectvec_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_rectvec_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let bad (x : ZMod (m + n)) := x + (r a : ZMod (m + n)) ≠
    join (Sum.map (fun u => u + (r a : ZMod m)) (fun v => v + (r a : ZMod n)) (join.symm x))
  have h (x : ZMod (m + n)) (y : W) :
      full (e (x,y)) a ≠ mwSplitRingShift cut left right (e (x,y)) a ↔ bad x := by
    obtain ⟨z, rfl⟩ := join.surjective x
    cases z with
    | inl x =>
      have he := mw_rectvec_cut_equiv_left join e e₁ e₂ x y
      change cut (Sum.inl (e₁ (x,y))) = e (join (Sum.inl x), y) at he
      have hs : cut.symm (e (join (Sum.inl x), y)) = Sum.inl (e₁ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inl, full, left,
        mw_rectvec_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inl x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inl (e₁ (x + (r a : ZMod m), s y a))) ↔ bad (join (Sum.inl x))
      rw [mw_rectvec_cut_equiv_left join e e₁ e₂]
      simp [bad]
    | inr x =>
      have he := mw_rectvec_cut_equiv_right join e e₁ e₂ x y
      change cut (Sum.inr (e₂ (x,y))) = e (join (Sum.inr x), y) at he
      have hs : cut.symm (e (join (Sum.inr x), y)) = Sum.inr (e₂ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inr, full, right,
        mw_rectvec_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inr x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inr (e₂ (x + (r a : ZMod n), s y a))) ↔ bad (join (Sum.inr x))
      rw [mw_rectvec_cut_equiv_right join e e₁ e₂]
      simp [bad]
  change (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤ _
  have hc := mw_rectvec_changed_target_count (m := m) (n := n) (r a)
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

private theorem mw_rectvec_cut_log_bound {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type} {D : Type*} [Fintype W] [Fintype D]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (s : W → D → W) (σ : V → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ)
    (h₁ : ∀ x, σ ((mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂) (Sum.inl x)) = σ₁ x)
    (h₂ : ∀ x, σ ((mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂) (Sum.inr x)) = σ₂ x)
    (β b : ℝ) :
    let full := mw_rectvec_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_rectvec_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_rectvec_transport_shift e₂ (fun d => (r d : ZMod n)) s
    let logZ {X : Type} [Fintype X] [DecidableEq X] (shift : X → D → X) (profile : X → ℝ) :=
      Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J profile b) β)
    |logZ full σ - (logZ left σ₁ + logZ right σ₂)| ≤
      mwPeriodicRectangleSeamCost q J r β * (Fintype.card W : ℝ) := by
  let full := mw_rectvec_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_rectvec_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_rectvec_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let split := mwSplitRingShift (mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂) left right
  have hFactor := mw_signed_split_partition (mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂)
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
  exact_mod_cast mw_rectvec_retarget_count e e₁ e₂ r s a

private theorem mw_rectvec_scale_log_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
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

private theorem mw_rectvec_scale_pressure_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0) {w : ℕ} (hw : 0 < w)
    (hDefect : ∀ u v, 0 < u → 0 < v → |g (u + v) - (g u + g v)| ≤ C * (w : ℝ))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    dist (g (k * m) / ((↑(k * m) : ℝ) * (w : ℝ))) (g m / ((m : ℝ) * (w : ℝ))) ≤
      C / (m : ℝ) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := mw_rectvec_scale_log_bound g (C * (w : ℝ)) (by positivity) hZero hDefect hm k
  rw [Real.dist_eq, Nat.cast_mul]
  have he : g (k * m) / ((k : ℝ) * m * w) - g m / ((m : ℝ) * w) =
      (g (k * m) - (k : ℝ) * g m) / ((k : ℝ) * m * w) := by
    field_simp
  have hDen := mul_pos (mul_pos hk' hm') hw'
  rw [he, abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  convert h using 1
  field_simp

private theorem mw_rectvec_pressure_bound_of_defects (L : ℕ → ℕ → ℝ) (Cx Cy : ℝ)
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
    mw_rectvec_scale_pressure_bound (fun a => L a n) Cx hCx (hx₀ n) hn
      (fun u v hu hv => (hDefect u v n hu hv hn).1) hm hk
  have hy (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
      dist (P m (k * n)) (P m n) ≤ Cy / (n : ℝ) := by
    have h := mw_rectvec_scale_pressure_bound (fun a => L m a) Cy hCy (hy₀ m) hm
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


private def mw_rectvec_profile {l : ℕ} {W V : Type*} (h : 2 ∣ l)
    (e : ZMod l × W ≃ V) (χ : W → ZMod 2) (x : V) : ℝ :=
  if ZMod.castHom h (ZMod 2) (e.symm x).1 + χ (e.symm x).2 = 0 then 1 else -1

private theorem mw_rectvec_join_parity_left {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (hm : 2 ∣ m) (hn : 2 ∣ n) (x : ZMod m) :
    ZMod.castHom (dvd_add hm hn) (ZMod 2) (mw_rectvec_join m n (Sum.inl x)) =
      ZMod.castHom hm (ZMod 2) x := by
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, mw_rectvec_join_left_val]

private theorem mw_rectvec_join_parity_right {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (hm : 2 ∣ m) (hn : 2 ∣ n) (x : ZMod n) :
    ZMod.castHom (dvd_add hm hn) (ZMod 2) (mw_rectvec_join m n (Sum.inr x)) =
      ZMod.castHom hn (ZMod 2) x := by
  have hm0 : (m : ZMod 2) = 0 := by simpa using (ZMod.natCast_eq_zero_iff m 2).2 hm
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, mw_rectvec_join_right_val, Nat.cast_add, hm0,
    zero_add]

private theorem mw_rectvec_cut_profile_left {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type*} (e : ZMod (m + n) × W ≃ V)
    (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (hm : 2 ∣ m) (hn : 2 ∣ n) (χ : W → ZMod 2) (x : V₁) :
    mw_rectvec_profile (dvd_add hm hn) e χ
      (mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂ (Sum.inl x)) =
      mw_rectvec_profile hm e₁ χ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e₁.surjective x
  simp only [mw_rectvec_cut_equiv_left, mw_rectvec_profile, Equiv.symm_apply_apply,
    mw_rectvec_join_parity_left hm hn]

private theorem mw_rectvec_cut_profile_right {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type*} (e : ZMod (m + n) × W ≃ V)
    (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (hm : 2 ∣ m) (hn : 2 ∣ n) (χ : W → ZMod 2) (x : V₂) :
    mw_rectvec_profile (dvd_add hm hn) e χ
      (mw_rectvec_cut_equiv (mw_rectvec_join m n) e e₁ e₂ (Sum.inr x)) =
      mw_rectvec_profile hn e₂ χ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e₂.surjective x
  simp only [mw_rectvec_cut_equiv_right, mw_rectvec_profile, Equiv.symm_apply_apply,
    mw_rectvec_join_parity_right hm hn]

private noncomputable def mw_rectvec_rectangle_log {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (m n : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else if hu : 2 ∣ m then if hv : 2 ∣ n then
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition (mw_finite_range_hermitian q
      (fun (x : ZMod m × ZMod n) a => (x.1 + ((r a).1 : ZMod m), x.2 + ((r a).2 : ZMod n)))
      J (mwEvenRectangleSign hu hv) b) β)
  else 0 else 0

private theorem mw_rectvec_even_twice (n : ℕ) : 2 ∣ 2 * n := ⟨n, rfl⟩

private theorem mw_rectvec_twice_succ_ne (n : ℕ) : 2 * (n + 1) ≠ 0 := by omega

private theorem mw_rectvec_profile_rectangle {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n) :
    mw_rectvec_profile hm (Equiv.refl (ZMod m × ZMod n)) (ZMod.castHom hn (ZMod 2)) =
      mwEvenRectangleSign hm hn := rfl

private theorem mw_rectvec_profile_rectangle_swap {m n : ℕ} (hm : 2 ∣ m) (hn : 2 ∣ n) :
    mw_rectvec_profile hm (Equiv.prodComm (ZMod m) (ZMod n)) (ZMod.castHom hn (ZMod 2)) =
      mwEvenRectangleSign hn hm := by
  funext x
  change (if ZMod.castHom hm (ZMod 2) x.2 + ZMod.castHom hn (ZMod 2) x.1 = 0 then 1 else -1) = _
  rw [add_comm]
  rfl

set_option maxHeartbeats 1200000 in
private theorem mw_rectvec_rectangle_defects {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hm : 2 ∣ u) (hn : 2 ∣ v) (hk : 2 ∣ w) :
    let L := mw_rectvec_rectangle_log q J r β b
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
  have hx := mw_rectvec_cut_log_bound e e₁ e₂ q J (fun a => (r a).1)
    (fun (y : ZMod w) a => y + ((r a).2 : ZMod w))
    (mw_rectvec_profile (dvd_add hm hn) e χ) (mw_rectvec_profile hm e₁ χ) (mw_rectvec_profile hn e₂ χ)
    (mw_rectvec_cut_profile_left e e₁ e₂ hm hn χ) (mw_rectvec_cut_profile_right e e₁ e₂ hm hn χ) β b
  have hy := mw_rectvec_cut_log_bound f f₁ f₂ q J (fun a => (r a).2)
    (fun (x : ZMod w) a => x + ((r a).1 : ZMod w))
    (mw_rectvec_profile (dvd_add hm hn) f χ) (mw_rectvec_profile hm f₁ χ) (mw_rectvec_profile hn f₂ χ)
    (mw_rectvec_cut_profile_left f f₁ f₂ hm hn χ) (mw_rectvec_cut_profile_right f f₁ f₂ hm hn χ) β b
  dsimp only [mw_rectvec_transport_shift, e, e₁, e₂, χ] at hx
  dsimp only [mw_rectvec_transport_shift, f, f₁, f₂, χ] at hy
  simp only [mw_rectvec_profile_rectangle, ZMod.card] at hx
  simp only [mw_rectvec_profile_rectangle_swap, ZMod.card] at hy
  refine ⟨?_, ?_⟩
  all_goals
    dsimp only [mw_rectvec_rectangle_log]
    simp only [dite_eq_right hu.ne', dite_eq_right hv.ne', dite_eq_right hw.ne',
      dite_eq_right hsum, dite_eq_left hm, dite_eq_left hn, dite_eq_left hk,
      dite_eq_left (dvd_add hm hn)]
  · exact hx
  · exact hy

private theorem mw_rectvec_seam_nonneg {D : Type*} [Fintype D] (q : ℕ) (J : D → ℝ)
    (r : D → ℤ) (β : ℝ) : 0 ≤ mwPeriodicRectangleSeamCost q J r β := by
  unfold mwPeriodicRectangleSeamCost mwHigherSpinCasimir
  positivity

private theorem mw_rectvec_limit_of_seams {P : ℕ → ℕ → ℝ} {p Cx Cy : ℝ}
    (hP : ∀ m n : ℕ, |P m n - p| ≤ Cx / (↑(m + 1) : ℝ) + Cy / (↑(n + 1) : ℝ))
    (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    Tendsto (fun n => P (L n) (W n)) atTop (𝓝 p) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx : Tendsto (fun n => Cx / (↑(L n + 1) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_succ, mul_one_div, mul_zero, Function.comp_apply] using (h.comp hL).const_mul Cx
  have hy : Tendsto (fun n => Cy / (↑(W n + 1) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_succ, mul_one_div, mul_zero, Function.comp_apply] using (h.comp hW).const_mul Cy
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa only [Real.dist_eq] using hP (L n) (W n)) ?_
  simpa only [add_zero] using hx.add hy

private theorem mw_rectvec_uniform_pressure_at_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, ∀ L W : ℕ → ℕ, Tendsto L atTop atTop → Tendsto W atTop atTop →
      Tendsto (fun n => mwFiniteRangePressure q
        (fun (x : ZMod (L n + 1) × ZMod (W n + 1)) a => mwFiniteRangeRectangleShift (r a) x)
        J (fun _ => 1) β b) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := mw_periodic_rectangle_pressure_bound q J r β b
  let P (m n : ℕ) := mwPeriodicRectangleLogPartition q J r β b (m + 1) (n + 1) /
    ((↑(m + 1) : ℝ) * (↑(n + 1) : ℝ))
  refine ⟨p, fun L W hL hW => ?_⟩
  have hLimit := mw_rectvec_limit_of_seams (P := P)
    (fun m n => hp (m + 1) (n + 1) (Nat.succ_pos _) (Nat.succ_pos _)) L W hL hW
  simpa only [P, mwPeriodicRectangleLogPartition, show ∀ n : ℕ, n + 1 ≠ 0 by omega,
    dite_false, mwFiniteRangePressure, Fintype.card_prod, ZMod.card, Nat.cast_mul,
    mwFiniteRangeRectangleShift] using hLimit

private theorem mw_rectvec_checkerboard_pressure_at_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, ∀ L W : ℕ → ℕ, Tendsto L atTop atTop → Tendsto W atTop atTop →
      Tendsto (fun n => mwFiniteRangePressure q
        (fun (x : ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) a => mwFiniteRangeRectangleShift (r a) x)
        J (mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) β b) atTop (𝓝 p) := by
  let g := fun m n => mw_rectvec_rectangle_log q J r β b (2 * m) (2 * n)
  let Cx := mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β * 2
  let Cy := mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β * 2
  have hCx : 0 ≤ Cx := mul_nonneg (mw_rectvec_seam_nonneg q J _ β) (by norm_num)
  have hCy : 0 ≤ Cy := mul_nonneg (mw_rectvec_seam_nonneg q J _ β) (by norm_num)
  have hDefect (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      |g (u + v) w - (g u w + g v w)| ≤ Cx * (w : ℝ) ∧
      |g w (u + v) - (g w u + g w v)| ≤ Cy * (w : ℝ) := by
    simpa only [g, Cx, Cy, Nat.mul_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      mw_rectvec_rectangle_defects q J r β b (2 * u) (2 * v) (2 * w) (by omega) (by omega)
        (by omega) (mw_rectvec_even_twice u) (mw_rectvec_even_twice v) (mw_rectvec_even_twice w)
  obtain ⟨p, hp⟩ := mw_rectvec_pressure_bound_of_defects g Cx Cy hCx hCy
    (by simp [g, mw_rectvec_rectangle_log])
    (fun m => by simp [g, mw_rectvec_rectangle_log]) hDefect
  let P (m n : ℕ) := g (m + 1) (n + 1) / ((↑(m + 1) : ℝ) * (↑(n + 1) : ℝ))
  refine ⟨p / 4, fun L W hL hW => ?_⟩
  have hLimit := mw_rectvec_limit_of_seams (P := P)
    (fun m n => hp (m + 1) (n + 1) (Nat.succ_pos _) (Nat.succ_pos _)) L W hL hW
  have hNorm (x y : ℝ) : x * y * 4 = (2 * x) * (2 * y) := by ring
  simpa only [P, g, mw_rectvec_rectangle_log, mw_rectvec_twice_succ_ne, mw_rectvec_even_twice,
    dite_false, dite_true, mwFiniteRangePressure, Fintype.card_prod, ZMod.card, Nat.cast_mul,
    Nat.cast_ofNat, div_div, hNorm, mwFiniteRangeRectangleShift] using hLimit.div_const 4

private theorem mw_rectvec_checkerboard_diagonal {n : ℕ} (h : 2 ∣ n) :
    mwEvenRectangleSign h h = mwEvenSquareSign h := by
  funext x
  unfold mwEvenRectangleSign mwEvenSquareSign mwEvenRingSign
  rw [map_add]

/-- The uniform rectangular thermodynamic pressure agrees with the square
pressure along any pair of independently diverging side lengths. -/
theorem mw_uniform_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (L n + 1) × ZMod (W n + 1)) a => mwFiniteRangeRectangleShift (r a) x)
          J (fun _ => 1) β b) atTop (𝓝 (F b)) := by
  obtain ⟨F, hF, hZero⟩ := mw_periodic_square_pressure_zero_field q J r β hβ
  refine ⟨F, hZero, fun b L W hL hW => ?_⟩
  obtain ⟨p, hp⟩ := mw_rectvec_uniform_pressure_at_field q J r β b
  have hDiag := hp id id tendsto_id tendsto_id
  have hEq : p = F b := tendsto_nhds_unique hDiag (hF b)
  rw [← hEq]
  exact hp L W hL hW

/-- The even checkerboard rectangular thermodynamic pressure agrees with
the even checkerboard square pressure for independently diverging sides. -/
theorem mw_staggered_rectangle_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ F : ℝ → ℝ, HasDerivAt F 0 0 ∧
      ∀ b (L W : ℕ → ℕ), Tendsto L atTop atTop → Tendsto W atTop atTop →
        Tendsto (fun n => mwFiniteRangePressure q
          (fun (x : ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) a => mwFiniteRangeRectangleShift (r a) x)
          J (mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) β b) atTop (𝓝 (F b)) := by
  obtain ⟨F, hF, hZero⟩ := mw_even_square_staggered_pressure_zero_field q J r β hβ
  refine ⟨F, hZero, fun b L W hL hW => ?_⟩
  obtain ⟨p, hp⟩ := mw_rectvec_checkerboard_pressure_at_field q J r β b
  have hDiag := hp id id tendsto_id tendsto_id
  have hEq : p = F b := by
    apply tendsto_nhds_unique hDiag
    simpa only [mw_rectvec_checkerboard_diagonal, id_eq, mwFiniteRangeRectangleShift,
      mwFiniteRangeSquareShift] using hF b
  rw [← hEq]
  exact hp L W hL hW

/-- Full uniform-source vector magnetization vanishes on rectangles
with both sides independently diverging and subextensive boundary terms. -/
theorem mw_uniform_rectangle_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β)
    (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    mwVectorStableResponse (V := fun n => ZMod (L n + 1) × ZMod (W n + 1)) q
      (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J (fun _ _ => 1) β := by
  obtain ⟨F, hZero, hP⟩ := mw_uniform_rectangle_pressure_zero_field q J r β hβ
  exact mw_finite_range_vector_stable_response (V := fun n => ZMod (L n + 1) × ZMod (W n + 1)) q
    (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J (fun _ _ => 1) (by simp) β hβ F
    (fun b => hP b L W hL hW) hZero

/-- Full checkerboard vector magnetization vanishes on even rectangles
with both sides independently diverging and subextensive boundary terms. -/
theorem mw_staggered_rectangle_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β)
    (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) q
      (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J
      (fun n => mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) β := by
  obtain ⟨F, hZero, hP⟩ := mw_staggered_rectangle_pressure_zero_field q J r β hβ
  refine mw_finite_range_vector_stable_response
    (V := fun n => ZMod (2 * (L n + 1)) × ZMod (2 * (W n + 1))) q
    (fun _ x a => mwFiniteRangeRectangleShift (r a) x) J
    (fun n => mwEvenRectangleSign ⟨L n + 1, rfl⟩ ⟨W n + 1, rfl⟩) ?_ β hβ F
    (fun b => hP b L W hL hW) hZero
  intro n x
  unfold mwEvenRectangleSign
  split_ifs <;> norm_num

end Coelestis.CriticalPhenomena
