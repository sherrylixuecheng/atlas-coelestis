import Coelestis.CriticalPhenomena.MerminWagnerAnchoredPressureParent

/-!
# CP-11 · Open checkerboard boxes without a parity restriction

Deleting every wrap bond realizes the open integer chain or rectangle.
The cut correction has subextensive Euclidean operator norm when the sides
diverge. The common anchored pressure limit therefore controls the actual
open-boundary vector Gibbs magnetization at either side parity.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- Delete bonds whose integer endpoints leave either coordinate interval
of an open rectangle with independently chosen lengths. -/
def mwOpenRectangleCut (m n : ℕ) [NeZero m] [NeZero n] (r : ℤ × ℤ) : Finset (ZMod m × ZMod n) :=
  ((mwOpenRingCut m r.1).product Finset.univ) ∪ (Finset.univ.product (mwOpenRingCut n r.2))

/-- Actual open-chain vector magnetization in the anchored alternating source. -/
noncomputable def mwAnchoredOpenRingMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    {B : Matrix (ZMod L → Fin (q + 1)) (ZMod L → Fin (q + 1)) ℂ} (hB : B.IsHermitian)
    (β : ℝ) (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s (x : ZMod L) (a : D) := x + (r a : ZMod L)
  let hCut := mw_cut_bond_boundary_hermitian q s J (fun a => mwOpenRingCut L (r a))
  mwVectorGibbsMagnetization q s J mwAnchoredRingSign (hB.add hCut) β f

/-- Actual open-rectangle vector magnetization in the anchored checkerboard source. -/
noncomputable def mwAnchoredOpenRectangleMagnetization {D : Type*} [Fintype D]
    (m n : ℕ) [NeZero m] [NeZero n] (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    {B : Matrix ((ZMod m × ZMod n) → Fin (q + 1)) ((ZMod m × ZMod n) → Fin (q + 1)) ℂ}
    (hB : B.IsHermitian) (β : ℝ) (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s (x : ZMod m × ZMod n) (a : D) := mwFiniteRangeRectangleShift (r a) x
  let hCut := mw_cut_bond_boundary_hermitian q s J (fun a => mwOpenRectangleCut m n (r a))
  mwVectorGibbsMagnetization q s J mwAnchoredRectangleSign (hB.add hCut) β f

private theorem mw_oddopen_cut_norm {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    ‖mwCutBondBoundary q s J cut‖ ≤
      (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * ((cut a).card : ℝ) := by
  unfold mwCutBondBoundary
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ cut a, |J a| * (3 * mwHigherSpinCasimir q) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mw_open_bond_operator_norm_bound q x (s x a)) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private theorem mw_oddopen_ring_count (n : ℕ) [NeZero n] (r : ℤ) :
    (mwOpenRingCut n r).card ≤ r.natAbs := by
  classical
  let S := mwOpenRingCut n r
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
      have hx' : x ∈ Finset.univ.filter
          (fun y : ZMod n => ¬ (0 ≤ (y.val : ℤ) + r ∧ (y.val : ℤ) + r < (n : ℤ))) := hx
      have hx₁ := (Finset.mem_filter.mp hx').2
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
      have hx' : x ∈ Finset.univ.filter
          (fun y : ZMod n => ¬ (0 ≤ (y.val : ℤ) + r ∧ (y.val : ℤ) + r < (n : ℤ))) := hx
      have hx₁ := (Finset.mem_filter.mp hx').2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_zero]
    omega

private theorem mw_oddopen_added_ratio {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (B C : ∀ n, Matrix (ι n) (ι n) ℂ) (N : ℕ → ℝ) (hN : ∀ n, 0 ≤ N n)
    (hB : Tendsto (fun n => ‖B n‖ / N n) atTop (𝓝 0))
    (hC : Tendsto (fun n => ‖C n‖ / N n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖B n + C n‖ / N n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (norm_nonneg _) (hN n)) ?_
    (by simpa only [add_zero] using hB.add hC)
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (hN n)

private theorem mw_oddopen_diffuse_cost (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (C : ℝ) :
    Tendsto (fun n => C / (↑(L n + 1) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp ((tendsto_add_atTop_nat 1).comp hL)
  exact h

/-- Deleting rectangle wraps has an operator norm bound with a separate
transverse length for each seam. -/
theorem mw_open_rectangle_boundary_opNorm_bound {D : Type*} [Fintype D] (m n : ℕ)
    [NeZero m] [NeZero n] (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) :
    ‖mwCutBondBoundary q
      (fun (x : ZMod m × ZMod n) a => mwFiniteRangeRectangleShift (r a) x) J
      (fun a => mwOpenRectangleCut m n (r a))‖ ≤
        (3 * mwHigherSpinCasimir q) * ∑ a, |J a| *
          ((r a).1.natAbs * n + (r a).2.natAbs * m : ℕ) := by
  have hcount (a : D) : (mwOpenRectangleCut m n (r a)).card ≤
      (r a).1.natAbs * n + (r a).2.natAbs * m := by
    let X := mwOpenRingCut m (r a).1
    let Y := mwOpenRingCut n (r a).2
    let U : Finset (ZMod m) := Finset.univ
    let V : Finset (ZMod n) := Finset.univ
    have hU : U.card = m := by simp [U, ZMod.card]
    have hV : V.card = n := by simp [V, ZMod.card]
    have hX : (X.product V).card = X.card * n :=
      (Finset.card_product X V).trans (congrArg (X.card * ·) hV)
    have hY : (U.product Y).card = Y.card * m :=
      (Finset.card_product U Y).trans ((congrArg (· * Y.card) hU).trans (mul_comm _ _))
    change ((X.product V) ∪ (U.product Y)).card ≤ _
    calc
      _ ≤ (X.product V).card + (U.product Y).card := Finset.card_union_le _ _
      _ = X.card * n + Y.card * m := congrArg₂ (· + ·) hX hY
      _ ≤ _ := add_le_add (Nat.mul_le_mul_right _ (mw_oddopen_ring_count m _))
        (Nat.mul_le_mul_right _ (mw_oddopen_ring_count n _))
  refine (mw_oddopen_cut_norm (V := ZMod m × ZMod n) q
    (fun x a => mwFiniteRangeRectangleShift (r a) x) J (fun a => mwOpenRectangleCut m n (r a))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold mwHigherSpinCasimir; positivity)
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast hcount a

/-- Open chains of arbitrary parity have vanishing alternating vector
magnetization in the joint weak-field and thermodynamic limit. -/
theorem mw_anchored_open_ring_vector_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop)
    (B : ∀ n, Matrix (ZMod (L n + 1) → Fin (q + 1)) (ZMod (L n + 1) → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian)
    (hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n + 1)) : ℝ)) atTop (𝓝 0))
    (f : ℕ → Fin 3 → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => mwAnchoredOpenRingMagnetization (L n + 1) q J r (hB n) β (f n))
      atTop (𝓝 0) := by
  let s (n : ℕ) (x : ZMod (L n + 1)) (a : D) := x + (r a : ZMod (L n + 1))
  let cut (n : ℕ) (a : D) := mwOpenRingCut (L n + 1) (r a)
  let Bc (n : ℕ) := mwCutBondBoundary q (s n) J (cut n)
  let C : ℝ := (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).natAbs
  let N (n : ℕ) := (Fintype.card (ZMod (L n + 1)) : ℝ)
  have hb : Tendsto (fun n => ‖Bc n‖ / N n) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ (mw_oddopen_diffuse_cost L hL C)
    intro n
    dsimp only [N]
    rw [ZMod.card]
    exact div_le_div_of_nonneg_right (mw_open_ring_boundary_opNorm_bound (L n + 1) q J r) (by positivity)
  have hTot := mw_oddopen_added_ratio B Bc N (fun _ => by dsimp [N]; positivity) hSmall hb
  obtain ⟨F, hZero, hP⟩ := mw_anchored_ring_pressure_zero_field q J r β hβ
  have hv := mw_finite_range_vector_stable_response (V := fun n => ZMod (L n + 1)) q s J
    (fun _ => mwAnchoredRingSign) (fun n x => by unfold mwAnchoredRingSign; split_ifs <;> norm_num)
    β hβ F (fun b => hP b L hL) hZero
  exact hv id tendsto_id (fun n => B n + Bc n)
    (fun n => (hB n).add (mw_cut_bond_boundary_hermitian q (s n) J (cut n))) hTot f hf

/-- Open rectangles of arbitrary side parities have vanishing checkerboard
vector magnetization when both side lengths independently diverge. -/
theorem mw_anchored_open_rectangle_vector_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) (L W : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop)
    (B : ∀ n, Matrix ((ZMod (L n + 1) × ZMod (W n + 1)) → Fin (q + 1))
      ((ZMod (L n + 1) × ZMod (W n + 1)) → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian)
    (hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n + 1) × ZMod (W n + 1)) : ℝ))
      atTop (𝓝 0))
    (f : ℕ → Fin 3 → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => mwAnchoredOpenRectangleMagnetization (L n + 1) (W n + 1) q J r (hB n) β (f n))
      atTop (𝓝 0) := by
  let s (n : ℕ) (x : ZMod (L n + 1) × ZMod (W n + 1)) (a : D) := mwFiniteRangeRectangleShift (r a) x
  let cut (n : ℕ) (a : D) := mwOpenRectangleCut (L n + 1) (W n + 1) (r a)
  let Bc (n : ℕ) := mwCutBondBoundary q (s n) J (cut n)
  let Cx : ℝ := (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).1.natAbs
  let Cy : ℝ := (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).2.natAbs
  let N (n : ℕ) := (Fintype.card (ZMod (L n + 1) × ZMod (W n + 1)) : ℝ)
  have hBoth : Tendsto (fun n => Cx / (↑(L n + 1) : ℝ) + Cy / (↑(W n + 1) : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using (mw_oddopen_diffuse_cost L hL Cx).add (mw_oddopen_diffuse_cost W hW Cy)
  have hb : Tendsto (fun n => ‖Bc n‖ / N n) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ hBoth
    intro n
    let x := (↑(L n + 1) : ℝ)
    let y := (↑(W n + 1) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    have hb' : ‖Bc n‖ ≤ Cx * y + Cy * x := by
      have h := mw_open_rectangle_boundary_opNorm_bound (L n + 1) (W n + 1) q J r
      have he :
          (3 * mwHigherSpinCasimir q) * ∑ a, |J a| *
            ((r a).1.natAbs * (W n + 1) + (r a).2.natAbs * (L n + 1) : ℕ) =
            Cx * y + Cy * x := by
        have hCast (a : D) :
            ((↑((r a).1.natAbs * (W n + 1) + (r a).2.natAbs * (L n + 1)) : ℝ)) =
              (↑(r a).1.natAbs : ℝ) * y + (↑(r a).2.natAbs : ℝ) * x := by
          simp only [x, y, Nat.cast_add, Nat.cast_mul]
        simp_rw [hCast, mul_add, ← mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add]
        dsimp only [Cx, Cy]
        ring
      exact h.trans_eq he
    have hN : N n = x * y := by simp [N, x, y, Fintype.card_prod, ZMod.card]
    rw [hN]
    refine (div_le_div_of_nonneg_right hb' (mul_nonneg hx.le hy.le)).trans_eq ?_
    change (Cx * y + Cy * x) / (x * y) = Cx / x + Cy / y
    field_simp
  have hTot := mw_oddopen_added_ratio B Bc N (fun _ => by dsimp [N]; positivity) hSmall hb
  obtain ⟨F, hZero, hP⟩ := mw_anchored_rectangle_pressure_zero_field q J r β hβ
  have hv := mw_finite_range_vector_stable_response (V := fun n => ZMod (L n + 1) × ZMod (W n + 1))
    q s J (fun _ => mwAnchoredRectangleSign)
    (fun n x => by unfold mwAnchoredRectangleSign; split_ifs <;> norm_num)
    β hβ F (fun b => hP b L W hL hW) hZero
  exact hv id tendsto_id (fun n => B n + Bc n)
    (fun n => (hB n).add (mw_cut_bond_boundary_hermitian q (s n) J (cut n))) hTot f hf

end Coelestis.CriticalPhenomena
