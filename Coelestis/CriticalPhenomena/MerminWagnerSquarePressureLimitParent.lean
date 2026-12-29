import Coelestis.CriticalPhenomena.MerminWagnerRingPressureLimitParent

/-!
# CP-11 · Thermodynamic pressure on periodic Heisenberg rectangles

For a finite set of weighted integer displacements, splitting a uniformly
sourced rectangle changes only bonds whose target moves at a cut. A product
partition and the Gibbs retargeting bound control the two seam costs.
Comparing rectangles at common multiples proves the pressure limit.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- The total log partition of the periodic rectangle, extended by zero
if either side length is zero. -/
noncomputable def mwPeriodicRectangleLogPartition {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) (m n : ℕ) : ℝ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition
      (mw_finite_range_hermitian q
        (fun (x : ZMod m × ZMod n) a => (x.1 + ((r a).1 : ZMod m), x.2 + ((r a).2 : ZMod n)))
        J (fun _ => 1) b) β)

/-- Seam cost per transverse site for a prescribed coordinate displacement. -/
noncomputable def mwPeriodicRectangleSeamCost {D : Type*} [Fintype D] (q : ℕ)
    (J : D → ℝ) (r : D → ℤ) (β : ℝ) : ℝ :=
  (2 * |β| * mwHigherSpinCasimir q) * ∑ a, |J a| * (2 * (r a).natAbs : ℕ)

private def mw_rect_join (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m + n)] :
    ZMod m ⊕ ZMod n ≃ ZMod (m + n) :=
  (((ZMod.finEquiv m).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
    finSumFinEquiv).trans (ZMod.finEquiv (m + n)).toEquiv

private theorem mw_rect_fin_equiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem mw_rect_fin_equiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  simpa only [RingEquiv.apply_symm_apply] using
    (mw_rect_fin_equiv_val ((ZMod.finEquiv n).symm x)).symm

private theorem mw_rect_join_left_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod m) :
    (mw_rect_join m n (Sum.inl x)).val = x.val := by
  simp [mw_rect_join, mw_rect_fin_equiv_val, finSumFinEquiv_apply_left, mw_rect_fin_equiv_symm_val]

private theorem mw_rect_join_right_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod n) :
    (mw_rect_join m n (Sum.inr x)).val = m + x.val := by
  simp [mw_rect_join, mw_rect_fin_equiv_val, finSumFinEquiv_apply_right, mw_rect_fin_equiv_symm_val]

private theorem mw_rect_zmod_step_val {n : ℕ} [NeZero n] (x : ZMod n) (r : ℤ)
    (hLo : 0 ≤ (x.val : ℤ) + r) (hHi : (x.val : ℤ) + r < (n : ℤ)) :
    ((x + (r : ZMod n)).val : ℤ) = (x.val : ℤ) + r := by
  have he : x + (r : ZMod n) = (((x.val : ℤ) + r : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [he, ZMod.val_intCast, Int.emod_eq_of_lt hLo hHi]

private theorem mw_rect_local_bad_count (n : ℕ) [NeZero n] (r : ℤ) :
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

private theorem mw_rect_changed_target_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (r : ℤ) :
    let e := mw_rect_join m n
    (Finset.univ.filter (fun x : ZMod (m + n) =>
      x + (r : ZMod (m + n)) ≠ e (Sum.map (fun u => u + (r : ZMod m))
        (fun v => v + (r : ZMod n)) (e.symm x)))).card ≤ 2 * r.natAbs := by
  classical
  let e := mw_rect_join m n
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
    have hv : (e (Sum.inl x)).val = x.val := mw_rect_join_left_val x
    have hFull := mw_rect_zmod_step_val (e (Sum.inl x)) r
      (by rw [hv]; exact hl) (by rw [hv]; omega)
    have hTarget : (e (Sum.inl (x + (r : ZMod m)))).val = (x + (r : ZMod m)).val :=
      mw_rect_join_left_val _
    rw [hFull, hv, hTarget, mw_rect_zmod_step_val x r hl hh]
  have hRight (x : ZMod n) (hx : bad (e (Sum.inr x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    rw [Equiv.symm_apply_apply, Sum.map_inr]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inr x)).val = m + x.val := mw_rect_join_right_val x
    have hFull := mw_rect_zmod_step_val (e (Sum.inr x)) r
      (by rw [hv]; omega) (by rw [hv]; omega)
    have hTarget : (e (Sum.inr (x + (r : ZMod n)))).val = m + (x + (r : ZMod n)).val :=
      mw_rect_join_right_val _
    rw [hFull, hv, hTarget]
    push_cast
    rw [mw_rect_zmod_step_val x r hl hh]
    ring
  change (Finset.univ.filter bad).card ≤ _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_sum_type]
  have hL : (∑ x : ZMod m, G (e (Sum.inl x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod m, G (e (Sum.inl x))) ≤
      (Finset.univ.filter (fun x : ZMod m =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)))).card from ?_).trans
        (mw_rect_local_bad_count m r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inl x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hLeft x hx), le_refl]
      · simp [G, hx]
  have hR : (∑ x : ZMod n, G (e (Sum.inr x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod n, G (e (Sum.inr x))) ≤
      (Finset.univ.filter (fun x : ZMod n =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card from ?_).trans
        (mw_rect_local_bad_count n r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inr x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hRight x hx), le_refl]
      · simp [G, hx]
  omega

private def mw_rect_transport_shift {A W V D : Type*} [Add A] (e : A × W ≃ V)
    (d : D → A) (s : W → D → W) (x : V) (a : D) : V :=
  e ((e.symm x).1 + d a, s (e.symm x).2 a)

private def mw_rect_cut_equiv {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) : V₁ ⊕ V₂ ≃ V :=
  (e₁.symm.sumCongr e₂.symm).trans
    ((Equiv.sumProdDistrib A B W).symm.trans ((join.prodCongr (Equiv.refl W)).trans e))

private theorem mw_rect_cut_equiv_left {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : A) (y : W) :
    mw_rect_cut_equiv join e e₁ e₂ (Sum.inl (e₁ (x, y))) = e (join (Sum.inl x), y) := by
  simp [mw_rect_cut_equiv]

private theorem mw_rect_cut_equiv_right {A B C W V V₁ V₂ : Type*} (join : A ⊕ B ≃ C)
    (e : C × W ≃ V) (e₁ : A × W ≃ V₁) (e₂ : B × W ≃ V₂) (x : B) (y : W) :
    mw_rect_cut_equiv join e e₁ e₂ (Sum.inr (e₂ (x, y))) = e (join (Sum.inr x), y) := by
  simp [mw_rect_cut_equiv]

private theorem mw_rect_retarget_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ D : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (r : D → ℤ) (s : W → D → W) (a : D) :
    let join := mw_rect_join m n
    let cut := mw_rect_cut_equiv join e e₁ e₂
    let full := mw_rect_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_rect_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_rect_transport_shift e₂ (fun d => (r d : ZMod n)) s
    (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤
      (2 * (r a).natAbs) * Fintype.card W := by
  classical
  let join := mw_rect_join m n
  let cut := mw_rect_cut_equiv join e e₁ e₂
  let full := mw_rect_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_rect_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_rect_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let bad (x : ZMod (m + n)) := x + (r a : ZMod (m + n)) ≠
    join (Sum.map (fun u => u + (r a : ZMod m)) (fun v => v + (r a : ZMod n)) (join.symm x))
  have h (x : ZMod (m + n)) (y : W) :
      full (e (x,y)) a ≠ mwSplitRingShift cut left right (e (x,y)) a ↔ bad x := by
    obtain ⟨z, rfl⟩ := join.surjective x
    cases z with
    | inl x =>
      have he := mw_rect_cut_equiv_left join e e₁ e₂ x y
      change cut (Sum.inl (e₁ (x,y))) = e (join (Sum.inl x), y) at he
      have hs : cut.symm (e (join (Sum.inl x), y)) = Sum.inl (e₁ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inl, full, left,
        mw_rect_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inl x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inl (e₁ (x + (r a : ZMod m), s y a))) ↔ bad (join (Sum.inl x))
      rw [mw_rect_cut_equiv_left join e e₁ e₂]
      simp [bad]
    | inr x =>
      have he := mw_rect_cut_equiv_right join e e₁ e₂ x y
      change cut (Sum.inr (e₂ (x,y))) = e (join (Sum.inr x), y) at he
      have hs : cut.symm (e (join (Sum.inr x), y)) = Sum.inr (e₂ (x,y)) := by
        rw [← he, Equiv.symm_apply_apply]
      simp only [mwSplitRingShift, hs, Sum.map_inr, full, right,
        mw_rect_transport_shift, Equiv.symm_apply_apply]
      change e (join (Sum.inr x) + (r a : ZMod (m + n)), s y a) ≠
        cut (Sum.inr (e₂ (x + (r a : ZMod n), s y a))) ↔ bad (join (Sum.inr x))
      rw [mw_rect_cut_equiv_right join e e₁ e₂]
      simp [bad]
  change (Finset.univ.filter (fun x : V => full x a ≠ mwSplitRingShift cut left right x a)).card ≤ _
  have hc := mw_rect_changed_target_count (m := m) (n := n) (r a)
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

private theorem mw_rect_cut_log_bound {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    {W V V₁ V₂ : Type} {D : Type*} [Fintype W] [Fintype D]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (e : ZMod (m + n) × W ≃ V) (e₁ : ZMod m × W ≃ V₁) (e₂ : ZMod n × W ≃ V₂)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (s : W → D → W) (β b : ℝ) :
    let full := mw_rect_transport_shift e (fun d => (r d : ZMod (m + n))) s
    let left := mw_rect_transport_shift e₁ (fun d => (r d : ZMod m)) s
    let right := mw_rect_transport_shift e₂ (fun d => (r d : ZMod n)) s
    let logZ {X : Type} [Fintype X] [DecidableEq X] (shift : X → D → X) :=
      Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J (fun _ => 1) b) β)
    |logZ full - (logZ left + logZ right)| ≤
      mwPeriodicRectangleSeamCost q J r β * (Fintype.card W : ℝ) := by
  let full := mw_rect_transport_shift e (fun d => (r d : ZMod (m + n))) s
  let left := mw_rect_transport_shift e₁ (fun d => (r d : ZMod m)) s
  let right := mw_rect_transport_shift e₂ (fun d => (r d : ZMod n)) s
  let split := mwSplitRingShift (mw_rect_cut_equiv (mw_rect_join m n) e e₁ e₂) left right
  have hFactor := mw_split_ring_partition (mw_rect_cut_equiv (mw_rect_join m n) e e₁ e₂)
    q left right J β b
  have hPos {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (shift : X → D → X) :
      0 < mwQuantumPartition (mw_finite_range_hermitian q shift J (fun _ => 1) b) β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hLog := congrArg Real.log hFactor
  rw [Real.log_mul (hPos left).ne' (hPos right).ne'] at hLog
  have h := mw_retargeted_log_partition_bound q full split J (fun _ => 1) β b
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
  exact_mod_cast mw_rect_retarget_count e e₁ e₂ r s a

private theorem mw_rect_scale_log_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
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

private theorem mw_rect_scale_pressure_bound (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0) {w : ℕ} (hw : 0 < w)
    (hDefect : ∀ u v, 0 < u → 0 < v → |g (u + v) - (g u + g v)| ≤ C * (w : ℝ))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    dist (g (k * m) / ((↑(k * m) : ℝ) * (w : ℝ))) (g m / ((m : ℝ) * (w : ℝ))) ≤
      C / (m : ℝ) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := mw_rect_scale_log_bound g (C * (w : ℝ)) (by positivity) hZero hDefect hm k
  rw [Real.dist_eq, Nat.cast_mul]
  have he : g (k * m) / ((k : ℝ) * m * w) - g m / ((m : ℝ) * w) =
      (g (k * m) - (k : ℝ) * g m) / ((k : ℝ) * m * w) := by
    field_simp
  have hDen := mul_pos (mul_pos hk' hm') hw'
  rw [he, abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  convert h using 1
  field_simp

private theorem mw_rect_pressure_bound_of_defects (L : ℕ → ℕ → ℝ) (Cx Cy : ℝ)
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
    mw_rect_scale_pressure_bound (fun a => L a n) Cx hCx (hx₀ n) hn
      (fun u v hu hv => (hDefect u v n hu hv hn).1) hm hk
  have hy (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
      dist (P m (k * n)) (P m n) ≤ Cy / (n : ℝ) := by
    have h := mw_rect_scale_pressure_bound (fun a => L m a) Cy hCy (hy₀ m) hm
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


/-- The log partition defect from splitting a periodic rectangle is
controlled by the transverse length and the cut-direction exchange range. -/
theorem mw_periodic_rectangle_log_partition_defects {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ)
    (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let L := mwPeriodicRectangleLogPartition q J r β b
    |L (u + v) w - (L u w + L v w)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β * (w : ℝ) ∧
    |L w (u + v) - (L w u + L w v)| ≤
      mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β * (w : ℝ) := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero w := ⟨hw.ne'⟩
  have huv : u + v ≠ 0 := by omega
  have : NeZero (u + v) := ⟨huv⟩
  have hx := mw_rect_cut_log_bound
    (Equiv.refl (ZMod (u + v) × ZMod w)) (Equiv.refl (ZMod u × ZMod w))
    (Equiv.refl (ZMod v × ZMod w)) q J (fun a => (r a).1)
    (fun (y : ZMod w) a => y + ((r a).2 : ZMod w)) β b
  have hy := mw_rect_cut_log_bound
    (Equiv.prodComm (ZMod (u + v)) (ZMod w)) (Equiv.prodComm (ZMod u) (ZMod w))
    (Equiv.prodComm (ZMod v) (ZMod w)) q J (fun a => (r a).2)
    (fun (x : ZMod w) a => x + ((r a).1 : ZMod w)) β b
  dsimp only [mw_rect_transport_shift] at hx hy
  simp only [ZMod.card] at hx hy
  refine ⟨?_, ?_⟩
  all_goals
    dsimp only [mwPeriodicRectangleLogPartition]
    simp only [dite_eq_right hu.ne', dite_eq_right hv.ne', dite_eq_right hw.ne',
      dite_eq_right huv]
  · exact hx
  · exact hy

/-- At fixed uniform field the periodic rectangular pressures have a
common thermodynamic limit, with explicit seam errors in both lengths. -/
theorem mw_periodic_rectangle_pressure_bound {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, ∀ m n : ℕ, 0 < m → 0 < n →
      |mwPeriodicRectangleLogPartition q J r β b m n / ((m : ℝ) * (n : ℝ)) - p| ≤
        mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β / (m : ℝ) +
        mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β / (n : ℝ) := by
  let L := mwPeriodicRectangleLogPartition q J r β b
  let Cx := mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β
  let Cy := mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β
  have hm (f : D → ℤ) : 0 ≤ mwPeriodicRectangleSeamCost q J f β := by
    unfold mwPeriodicRectangleSeamCost mwHigherSpinCasimir
    positivity
  exact mw_rect_pressure_bound_of_defects L Cx Cy (hm _) (hm _)
    (fun n => by simp [L, mwPeriodicRectangleLogPartition])
    (fun m => by by_cases hm : m = 0 <;> simp [L, mwPeriodicRectangleLogPartition, hm])
    (mw_periodic_rectangle_log_partition_defects q J r β b)

/-- The periodic square-torus pressure exists at each fixed uniform field. -/
theorem mw_periodic_square_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1) × ZMod (n + 1)) a => mwFiniteRangeSquareShift (r a) x)
      J (fun _ => 1) β b) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := mw_periodic_rectangle_pressure_bound q J r β b
  let P (n : ℕ) := mwPeriodicRectangleLogPartition q J r β b (n + 1) (n + 1) /
    ((↑(n + 1) : ℝ) * (↑(n + 1) : ℝ))
  let Cx := mwPeriodicRectangleSeamCost q J (fun a => (r a).1) β
  let Cy := mwPeriodicRectangleSeamCost q J (fun a => (r a).2) β
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hErr : Tendsto (fun n : ℕ => Cx / (↑(n + 1) : ℝ) + Cy / (↑(n + 1) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Nat.cast_succ, mul_one_div, mul_zero, add_zero] using (h.const_mul Cx).add (h.const_mul Cy)
  have hLimit : Tendsto P atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hBound (n : ℕ) : dist (P n) p ≤ Cx / (↑(n + 1) : ℝ) + Cy / (↑(n + 1) : ℝ) := by
      simpa only [P, Cx, Cy, Real.dist_eq] using hp (n + 1) (n + 1) (Nat.succ_pos _) (Nat.succ_pos _)
    exact squeeze_zero (fun _ => dist_nonneg) hBound hErr
  refine ⟨p, ?_⟩
  simpa only [P, mwPeriodicRectangleLogPartition, show ∀ n : ℕ, n + 1 ≠ 0 by omega,
    dite_false, mwFiniteRangePressure, Fintype.card_prod, ZMod.card, Nat.cast_mul,
    mwFiniteRangeSquareShift] using hLimit

/-- The thermodynamic pressure of the uniformly sourced finite-range
square torus is differentiable at zero field, with zero derivative. -/
theorem mw_periodic_square_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ, (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1) × ZMod (n + 1)) a => mwFiniteRangeSquareShift (r a) x)
      J (fun _ => 1) β b) atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  classical
  choose P hP using (fun b => mw_periodic_square_pressure_exists q J r β b)
  exact ⟨P, hP, mw_finite_range_square_pressure_zero_derivative q J r id tendsto_id
    (fun _ _ => 1) (by simp) β hβ P 1 (by norm_num) (fun b _ => hP b)⟩

end Coelestis.CriticalPhenomena
