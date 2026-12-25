import Coelestis.RateTheory.InstantonPeriodicGYLimit
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Global solutions of the Jacobi equation (RT-13)

Theory. The Gel'fand–Yaglom theorems use solutions of the Jacobi equation `m ÿ = W(τ) y` with
prescribed `y(0)`, `ẏ(0)`. For continuous `W` the equation is linear, so its solutions exist on
the whole line. This module proves that and removes the existence hypotheses from the Dirichlet
(`gelfand_yaglom`) and periodic (`periodic_gelfand_yaglom`) theorems.

Setting and assumptions: `m > 0`, `W : ℝ → ℝ` continuous. The equation is written as the
first-order system `jacobiField` for `(y, ẏ) ∈ ℝ × ℝ` (sup norm).

Proof sketch. On `[−T, T]` the field is clipped, `(clip_R ẏ, W(clip_T τ) clip_R y/m)`, which is
globally bounded and Lipschitz, so the Picard–Lindelöf theorem of Mathlib gives a solution on all
of `[−T, T]`. A Gronwall bound (forwards, and backwards after reflecting time) shows that the
solution stays in the ball of radius `R = ‖x₀‖ e^{KT}`, where clipping is inactive, so it solves
the Jacobi system. Solutions for `T = n + 1` agree on overlaps by Mathlib's uniqueness theorem and
are glued into one solution on `ℝ`.

Contents.
* `clip` with `abs_clip_sub_clip`, `abs_clip_le`, `abs_clip_le_self`, `clip_of_abs_le`.
* `jacobi_local_exists`: a solution on `[−T, T]`.
* `jacobi_global_exists`: a solution on `ℝ` of the first-order system.
* `jacobi_solution_exists`: `y`, `ẏ` on `ℝ` with `m ÿ = W y` and any data `y(0) = a`,
  `ẏ(0) = b`.
* `gelfand_yaglom_of_continuous`, `periodic_gelfand_yaglom_of_continuous`: the two
  Gel'fand–Yaglom limits with the solutions constructed rather than assumed.

Not covered: uniqueness on `ℝ` is used only on bounded intervals; dependence on parameters.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix
open scoped NNReal

namespace Coelestis.RateTheory

/-- Clipping to `[−R, R]`. -/
def clip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem abs_clip_sub_clip (R x y : ℝ) : |clip R x - clip R y| ≤ |x - y| := by
  unfold clip
  calc |max (-R) (min R x) - max (-R) (min R y)| =
        |max (min R x) (-R) - max (min R y) (-R)| := by rw [max_comm (-R), max_comm (-R)]
    _ ≤ |min R x - min R y| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |R - R| |x - y| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

theorem abs_clip_le_self (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ |x| := by
  have h := abs_clip_sub_clip R x 0
  have h0 : clip R 0 = 0 := by simp [clip, hR]
  rwa [h0, sub_zero, sub_zero] at h

theorem abs_clip_le (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ R := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_of_abs_le (R x : ℝ) (hx : |x| ≤ R) : clip R x = x := by
  rw [abs_le] at hx
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

/-- The Jacobi equation `m ÿ = W y` as a first-order system for `(y, ẏ)`. -/
noncomputable def jacobiField (m : ℝ) (W : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, W t * x.1 / m)

theorem norm_prod_le_of (x : ℝ × ℝ) (r : ℝ) (h1 : |x.1| ≤ r) (h2 : |x.2| ≤ r) : ‖x‖ ≤ r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h1 h2

theorem abs_fst_le_norm (x : ℝ × ℝ) : |x.1| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _

theorem abs_snd_le_norm (x : ℝ × ℝ) : |x.2| ≤ ‖x‖ := by
  rw [Prod.norm_def, ← Real.norm_eq_abs x.2]; exact le_max_right _ _

/-- Lipschitz bound of the Jacobi field where `|W| ≤ C`. -/
theorem jacobiField_dist_le (m C t : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hC : |W t| ≤ C)
    (x y : ℝ × ℝ) :
    dist (jacobiField m W t x) (jacobiField m W t y) ≤ max 1 (C / m) * dist x y := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_prod_le_of
  · simp only [jacobiField, Prod.fst_sub]
    calc |x.2 - y.2| = |(x - y).2| := rfl
      _ ≤ ‖x - y‖ := abs_snd_le_norm _
      _ ≤ max 1 (C / m) * ‖x - y‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · simp only [jacobiField, Prod.snd_sub]
    have hEq : W t * x.1 / m - W t * y.1 / m = W t * (x - y).1 / m := by
      simp only [Prod.fst_sub]; ring
    rw [hEq, abs_div, abs_mul, abs_of_pos hm]
    have h1 := abs_fst_le_norm (x - y)
    calc |W t| * |(x - y).1| / m ≤ C * ‖x - y‖ / m := by gcongr
      _ = C / m * ‖x - y‖ := by ring
      _ ≤ max 1 (C / m) * ‖x - y‖ := by gcongr; exact le_max_right _ _

/-- **Local existence on `[−T, T]`** for the Jacobi system with continuous `W`. -/
theorem jacobi_local_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (x₀ : ℝ × ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (jacobiField m W t (α t)) (Icc (-T) T) t := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hW.continuousOn
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hWb : ∀ t ∈ Icc (-T) T, |W t| ≤ C := fun t ht => by
    have := hC₀ t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  set K : ℝ := max 1 (C / m) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  set R : ℝ := ‖x₀‖ * Real.exp (K * T) with hR
  have hR0 : 0 ≤ R := by positivity
  have hclipT : ∀ t, clip T t ∈ Icc (-T) T := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  set F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (clip R x.2, W (clip T t) * clip R x.1 / m) with hF
  have hFeq : ∀ t x, F t x = jacobiField m (fun s => W (clip T s)) t (clip R x.1, clip R x.2) :=
    fun t x => rfl
  have hFlin : ∀ t x, ‖F t x‖ ≤ K * ‖x‖ := by
    intro t x
    apply norm_prod_le_of
    · calc |clip R x.2| ≤ |x.2| := abs_clip_le_self R _ hR0
        _ ≤ ‖x‖ := abs_snd_le_norm x
        _ ≤ K * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hK1
    · simp only [hF]
      rw [abs_div, abs_mul, abs_of_pos hm]
      calc |W (clip T t)| * |clip R x.1| / m ≤ C * ‖x‖ / m := by
            gcongr
            · exact hWb _ (hclipT t)
            · exact (abs_clip_le_self R _ hR0).trans (abs_fst_le_norm x)
        _ = C / m * ‖x‖ := by ring
        _ ≤ K * ‖x‖ := by gcongr; exact le_max_right _ _
  have hFbd : ∀ t x, ‖F t x‖ ≤ K * R := by
    intro t x
    have h := hFlin t (clip R x.1, clip R x.2)
    have hc : ‖((clip R x.1, clip R x.2) : ℝ × ℝ)‖ ≤ R :=
      norm_prod_le_of _ _ (abs_clip_le R _ hR0) (abs_clip_le R _ hR0)
    have hF' : F t (clip R x.1, clip R x.2) = F t x := by
      simp only [hF, clip_of_abs_le R _ (abs_clip_le R _ hR0)]
    rw [hF'] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc hK0)
  have hFLip : ∀ t, LipschitzWith ⟨K, hK0⟩ (F t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hFeq, hFeq]
    refine (jacobiField_dist_le m C t (fun s => W (clip T s)) hm (hWb _ (hclipT t)) _ _).trans ?_
    show K * _ ≤ K * _
    gcongr
    rw [dist_eq_norm, dist_eq_norm]
    apply norm_prod_le_of
    · calc |(clip R x.1, clip R x.2).1 - (clip R y.1, clip R y.2).1| ≤ |x.1 - y.1| :=
            abs_clip_sub_clip R _ _
        _ = |(x - y).1| := rfl
        _ ≤ ‖x - y‖ := abs_fst_le_norm _
    · calc |(clip R x.1, clip R x.2).2 - (clip R y.1, clip R y.2).2| ≤ |x.2 - y.2| :=
            abs_clip_sub_clip R _ _
        _ = |(x - y).2| := rfl
        _ ≤ ‖x - y‖ := abs_snd_le_norm _
  have hFcont : ∀ x, Continuous fun t => F t x := by
    intro x
    simp only [hF, clip]
    fun_prop
  -- Picard–Lindelöf on `[−T, T]`.
  set t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩ with ht₀
  have hPL : IsPicardLindelof F t₀ x₀ ⟨K * R * T, by positivity⟩ 0 ⟨K * R, by positivity⟩
      ⟨K, hK0⟩ := by
    refine ⟨fun t _ => (hFLip t).lipschitzOnWith, fun x _ => (hFcont x).continuousOn,
      fun t _ x _ => hFbd t x, ?_⟩
    simp only [ht₀, NNReal.coe_zero, sub_zero, sub_neg_eq_add, zero_add, max_self]
    exact le_rfl
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = x₀ := hα0
  have hαc : ContinuousOn α (Icc (-T) T) := fun t ht => (hα t ht).continuousWithinAt
  -- Gronwall forwards.
  have hFwd : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ R := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := α) (f' := fun t => F t (α t))
      (δ := ‖x₀‖) (K := K) (ε := 0) (a := 0) (b := T)
      (hαc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hα t ⟨by linarith [ht.1], ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩))
      (by rw [hα0'])
      (fun t _ => by rw [add_zero]; exact hFlin t (α t))
    intro t ht
    have h1 := h t ht
    rw [gronwallBound_ε0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2 hK0
  -- Gronwall backwards (reflected time).
  have hBwd : ∀ s ∈ Icc 0 T, ‖α (-s)‖ ≤ R := by
    have hcomp : ContinuousOn (α ∘ fun s : ℝ => -s) (Icc 0 T) :=
      hαc.comp continuousOn_neg (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := α ∘ fun s : ℝ => -s)
      (f' := fun s => (-1 : ℝ) • F (-s) (α (-s)))
      (δ := ‖x₀‖) (K := K) (ε := 0) (a := 0) (b := T) hcomp
      (fun s hs => by
        have hA : HasDerivWithinAt α (F (-s) (α (-s))) (Iic (-s)) (-s) :=
          (hα (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        exact hA.scomp s (hasDerivAt_neg s).hasDerivWithinAt
          (fun x hx => by simp only [mem_Ici] at hx; simp only [mem_Iic]; linarith))
      (by simp [hα0'])
      (fun s _ => by
        rw [add_zero, norm_smul, norm_neg, norm_one, one_mul]
        exact hFlin (-s) (α (-s)))
    intro s hs
    have h1 := h s hs
    rw [gronwallBound_ε0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hs.2 hK0
  have hBound : ∀ t ∈ Icc (-T) T, ‖α t‖ ≤ R := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · exact hFwd t ⟨h0, ht.2⟩
    · have := hBwd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [neg_neg] at this
  refine ⟨α, hα0', fun t ht => ?_⟩
  have hEq : F t (α t) = jacobiField m W t (α t) := by
    have hb := hBound t ht
    simp only [hF, jacobiField, clip_of_abs_le R _ ((abs_fst_le_norm _).trans hb),
      clip_of_abs_le R _ ((abs_snd_le_norm _).trans hb), clip_of_abs_le T t (abs_le.2 ht)]
  rw [← hEq]
  exact hα t ht

/-- **Global existence** for the Jacobi system with continuous `W`. -/
theorem jacobi_global_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (x₀ : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = x₀ ∧ ∀ t, HasDerivAt α (jacobiField m W t (α t)) t := by
  choose α hα0 hα using fun n : ℕ =>
    jacobi_local_exists m W hm hW x₀ ((n : ℝ) + 1) (by positivity)
  have hInt : ∀ (n : ℕ) (t : ℝ), |t| < n + 1 →
      HasDerivAt (α n) (jacobiField m W t (α n t)) t := by
    intro n t ht
    rw [abs_lt] at ht
    exact (hα n t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hCons : ∀ n k : ℕ, n ≤ k → ∀ t : ℝ, |t| ≤ n + 1 → α n t = α k t := by
    intro n k hnk t ht
    have hnk' : (n : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hnk
    obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -((n : ℝ) + 1)) (b := n + 1)).exists_bound_of_continuousOn
      hW.continuousOn
    have hK0 : 0 ≤ max 1 (max C₀ 0 / m) := le_trans zero_le_one (le_max_left _ _)
    have hLip : ∀ s ∈ Ioo (-((n : ℝ) + 1)) (n + 1),
        LipschitzOnWith ⟨max 1 (max C₀ 0 / m), hK0⟩ (jacobiField m W s) univ := by
      intro s hs
      refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      have hWs : |W s| ≤ max C₀ 0 := by
        have := hC₀ s (Ioo_subset_Icc_self hs)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact jacobiField_dist_le m _ s W hm hWs x y
    have hSub : Icc (-((n : ℝ) + 1)) (n + 1) ⊆ Icc (-((k : ℝ) + 1)) (k + 1) :=
      Icc_subset_Icc (by linarith) hnk'
    refine ODE_solution_unique_of_mem_Icc (s := fun _ => univ) (t₀ := 0) hLip
      ⟨by linarith, by linarith⟩
      (fun t ht => (hα n t ht).continuousWithinAt)
      (fun t ht => hInt n t (abs_lt.2 ⟨ht.1, ht.2⟩)) (fun _ _ => trivial)
      (fun t ht => ((hα k t (hSub ht)).continuousWithinAt).mono hSub)
      (fun t ht => hInt k t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun _ _ => trivial) (by rw [hα0, hα0]) (abs_le.1 ht)
  have hAgree : ∀ j k : ℕ, ∀ t : ℝ, |t| ≤ j + 1 → |t| ≤ k + 1 → α j t = α k t := by
    intro j k t hj hk
    rcases le_total j k with h | h
    · exact hCons j k h t hj
    · exact (hCons k j h t hk).symm
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [hα0], fun t => ?_⟩
  set n : ℕ := ⌈|t|⌉₊ with hn
  have hlt : |t| < n + 1 := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have hEv : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α n := by
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hlt)] with s hs
    exact hAgree _ n s ((Nat.le_ceil _).trans (by linarith)) hs.le
  have hD := (hInt n t hlt).congr_of_eventuallyEq hEv
  rwa [show α n t = α ⌈|t|⌉₊ t from rfl] at hD

/-- **Solutions of the Jacobi equation** `m ÿ = W y` exist on `ℝ` for every initial data. -/
theorem jacobi_solution_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (a b : ℝ) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = a ∧ y' 0 = b := by
  obtain ⟨α, hα0, hα⟩ := jacobi_global_exists m W hm hW (a, b)
  refine ⟨fun t => (α t).1, fun t => (α t).2, fun t => ?_, fun t => ?_, by simp [hα0],
    by simp [hα0]⟩
  · have h := hasFDerivAt_fst.comp_hasDerivAt t (hα t)
    convert h using 1 <;> rfl
  · have h := hasFDerivAt_snd.comp_hasDerivAt t (hα t)
    convert h using 1 <;> rfl

/-- **Gel'fand–Yaglom theorem for continuous `W`**, with the Jacobi solution constructed:
there is `y` with `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`, and the Dirichlet determinant ratio
tends to `y(L)/L`. -/
theorem gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = 0 ∧ y' 0 = 1 ∧
      Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
        (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  obtain ⟨y, y', hy, hy', hy0, hy'0⟩ := jacobi_solution_exists m W hm hW 0 1
  exact ⟨y, y', hy, hy', hy0, hy'0, gelfand_yaglom m L W y y' hm hL hW hy hy' hy0 hy'0⟩

/-- **Periodic Gel'fand–Yaglom theorem for continuous `W`**, with the fundamental solutions
constructed: the normalised periodic determinant tends to `tr M(L) − 2`. -/
theorem periodic_gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ u u' v v' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (W t * u t / m) t) ∧ u 0 = 1 ∧ u' 0 = 0 ∧
      (∀ t, HasDerivAt v (v' t) t) ∧ (∀ t, HasDerivAt v' (W t * v t / m) t) ∧
      v 0 = 0 ∧ v' 0 = 1 ∧
      Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
        (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  obtain ⟨u, u', hu, hu', hu0, hu'0⟩ := jacobi_solution_exists m W hm hW 1 0
  obtain ⟨v, v', hv, hv', hv0, hv'0⟩ := jacobi_solution_exists m W hm hW 0 1
  exact ⟨u, u', v, v', hu, hu', hu0, hu'0, hv, hv', hv0, hv'0,
    periodic_gelfand_yaglom m L W u u' v v' hm hL hW hu hu' hu0 hu'0 hv hv' hv0 hv'0⟩

end Coelestis.RateTheory
