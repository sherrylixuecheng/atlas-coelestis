import Coelestis.AdvancedQuantum.LevinsonThresholdOrder

/-!
# Tests for `LevinsonThresholdOrder` (QA-07.6, QA-07.7)

1. Known answer: the free Jost function `F ≡ -1` (threshold order `0`, `θ ≡ π`) has zero
   winding.
2. Witness for threshold order `m = 2` (the `ℓ ≥ 1` case): `F(k) = -(1 - ψ(k))²` with
   `ψ(k) = (e^{ik} - 1)/(ik)`. `F = k² G` with `G` entire and `G(0) = 1/4`, `F(-k) = conj F(k)`,
   `F → -1` in the closed upper half-plane, and `F` has no zero in the closed upper half-plane
   other than `k = 0`. All hypotheses of `levinson_count_even_threshold` hold, a continuous
   argument exists, and the count gives `θ(∞) - θ(0+) = π`: the double threshold zero counts as
   one bound state.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum.LevinsonThresholdOrderTest

open Coelestis.AdvancedQuantum

/-! ### Test 1: free Jost function -/

example : ∃ θ₀ θ₁ : ℝ, Tendsto (fun _ : ℝ => π) (𝓝[>] 0) (𝓝 θ₀) ∧
    Tendsto (fun _ : ℝ => π) atTop (𝓝 θ₁) ∧ θ₁ - θ₀ = 0 := by
  obtain ⟨θ₀, θ₁, h0, h1, hd⟩ := levinson_count_threshold_order (fun _ => -1) (fun _ => -1) 0
    (differentiable_const _) (fun k => by simp) (by norm_num) (fun k => by simp)
    tendsto_const_nhds (by simp) (fun k _ h => by simp at h) (fun k _ => by simp)
    (fun _ => π) continuousOn_const (fun k _ => by simp [exp_pi_mul_I])
  refine ⟨θ₀, θ₁, h0, h1, ?_⟩
  rw [hd]
  simp

/-! ### Test 2: a threshold zero of order two -/

/-- `(e^{ik} - 1)/k`, extended by `i` at `k = 0`. -/
noncomputable def wh : ℂ → ℂ := dslope (fun k : ℂ => exp (I * k)) 0

/-- `1 - ψ(k) = 1 + i (e^{ik} - 1)/k`. -/
noncomputable def wg (k : ℂ) : ℂ := 1 + I * wh k

/-- `(1 - ψ(k))/k`, extended at `0`. -/
noncomputable def wq : ℂ → ℂ := dslope wg 0

noncomputable def wG (k : ℂ) : ℂ := -(wq k) ^ 2

noncomputable def wF (k : ℂ) : ℂ := k ^ 2 * wG k

lemma wh_diff : Differentiable ℂ wh := by
  have h : Differentiable ℂ fun k : ℂ => exp (I * k) := by fun_prop
  exact differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr h.differentiableOn)

lemma wg_diff : Differentiable ℂ wg := (differentiable_const _).add
  ((differentiable_const _).mul wh_diff)

lemma wq_diff : Differentiable ℂ wq :=
  differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr wg_diff.differentiableOn)

lemma wG_diff : Differentiable ℂ wG := (wq_diff.pow 2).neg

lemma wh_zero : wh 0 = I := by
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul I).cexp
  rw [wh, dslope_same, h.deriv]
  simp

lemma wh_ne {k : ℂ} (hk : k ≠ 0) : wh k = (exp (I * k) - 1) / k := by
  rw [wh, dslope_of_ne _ hk, slope_def_field]
  simp

lemma wg_zero : wg 0 = 0 := by
  simp [wg, wh_zero]

lemma wg_ne {k : ℂ} (hk : k ≠ 0) : wg k = 1 + I * ((exp (I * k) - 1) / k) := by
  rw [wg, wh_ne hk]

lemma wq_ne {k : ℂ} (hk : k ≠ 0) : wq k = wg k / k := by
  rw [wq, dslope_of_ne _ hk, slope_def_field, wg_zero]
  simp

lemma wF_eq_neg_sq {k : ℂ} (hk : k ≠ 0) : wF k = -(wg k) ^ 2 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero _ hk
  rw [wF, wG, wq_ne hk, div_pow, div_eq_mul_inv]
  linear_combination (-(wg k) ^ 2) * mul_inv_cancel₀ hk2

lemma wF_zero : wF 0 = 0 := by simp [wF]

lemma wF_sym (x : ℝ) : wF (-(x : ℂ)) = conj (wF x) := by
  by_cases hx : x = 0
  · subst hx
    simp [wF_zero]
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have he : exp (I * -(x : ℂ)) = conj (exp (I * x)) := by
    rw [← Complex.exp_conj, map_mul, conj_I, conj_ofReal]
    ring_nf
  rw [wF_eq_neg_sq (neg_ne_zero.mpr hx'), wF_eq_neg_sq hx', wg_ne (neg_ne_zero.mpr hx'),
    wg_ne hx', he]
  simp only [map_neg, map_pow, map_add, map_one, map_mul, map_div₀, map_sub, conj_I,
    conj_ofReal]
  ring

lemma wF_lim : Tendsto wF (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  set l := Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im} with hl
  have hne0 : ∀ᶠ k in l, k ≠ 0 :=
    mem_inf_of_left ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono
      fun k hk => norm_pos_iff.mp hk)
  have hinv : Tendsto (fun k : ℂ => ‖k‖⁻¹) l (𝓝 0) := by
    have := ((tendsto_inv₀_cobounded (α := ℂ)).mono_left (inf_le_left (b := 𝓟 {k : ℂ | 0 ≤ k.im}))).norm
    simpa using this
  have hbound : ∀ᶠ k in l, ‖I * ((exp (I * k) - 1) / k)‖ ≤ 2 * ‖k‖⁻¹ := by
    filter_upwards [mem_inf_of_right (mem_principal_self {k : ℂ | 0 ≤ k.im})] with k hk
    have hk : 0 ≤ k.im := hk
    have he : ‖exp (I * k)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
      linarith
    rw [norm_mul, norm_I, one_mul, norm_div]
    rw [div_eq_mul_inv]
    gcongr
    calc ‖exp (I * k) - 1‖ ≤ ‖exp (I * k)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hsmall : Tendsto (fun k : ℂ => I * ((exp (I * k) - 1) / k)) l (𝓝 0) :=
    squeeze_zero_norm' hbound (by simpa using hinv.const_mul 2)
  have h := ((hsmall.const_add 1).pow 2).neg
  rw [add_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [hne0] with k hk
  rw [wF_eq_neg_sq hk, wg_ne hk]

/-- `wg` has no zero in the closed upper half-plane other than `0`. -/
lemma wg_ne_zero {k : ℂ} (hk : k ≠ 0) (him : 0 ≤ k.im) : wg k ≠ 0 := by
  intro h
  rw [wg_ne hk] at h
  have h2 : k + I * (exp (I * k) - 1) = 0 := by
    have e : k + I * (exp (I * k) - 1) = k * (1 + I * ((exp (I * k) - 1) / k)) := by
      rw [div_eq_mul_inv]
      linear_combination (-(I * (exp (I * k) - 1))) * mul_inv_cancel₀ hk
    rw [e, h, mul_zero]
  have he : exp (I * k) - 1 = I * k := by
    linear_combination (-I) * h2 + (exp (I * k) - 1) * I_mul_I
  rcases him.lt_or_eq with hpos | h0
  · -- `‖(e^c - 1)/c‖ < 1` for `c = ik`, `Re c < 0`.
    set c := I * k with hc
    have hc0 : c ≠ 0 := mul_ne_zero I_ne_zero hk
    have hcre : c.re = -k.im := by simp [hc]
    have hint : (∫ s in (0 : ℝ)..1, exp (c * s)) = 1 := by
      rw [integral_exp_mul_complex hc0]
      simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero]
      rw [he, div_self hc0]
    have hnorm : ∀ s : ℝ, ‖exp (c * s)‖ = Real.exp (c.re * s) := fun s => by
      rw [Complex.norm_exp]
      simp
    have hlt : (∫ s in (0 : ℝ)..1, ‖exp (c * s)‖) < ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
        (by fun_prop) continuousOn_const ?_ ⟨1, by simp, ?_⟩
      · intro s hs
        rw [hnorm, Real.exp_le_one_iff, hcre]
        nlinarith [hs.1]
      · rw [hnorm, mul_one, hcre, Real.exp_lt_one_iff]
        linarith
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun s : ℝ => exp (c * s)) zero_le_one
    rw [hint, norm_one] at hle
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlt
    linarith
  · -- real `k = x ≠ 0`: `e^{ix} - 1 = ix` forces `cos x = 1`, `sin x = x`.
    have hk' : k = (k.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
    set x := k.re
    have hx : x ≠ 0 := fun hx0 => hk (by rw [hk', hx0]; simp)
    rw [hk', show I * (x : ℂ) = x * I from mul_comm _ _] at he
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    rw [sub_re, exp_ofReal_mul_I_re] at hre
    rw [sub_im, exp_ofReal_mul_I_im] at him
    simp at hre him
    have hsc := Real.sin_sq_add_cos_sq x
    have hx2 : 0 < x ^ 2 := by positivity
    rw [him, show Real.cos x = 1 by linarith] at hsc
    linarith

lemma wF_ne_zero {k : ℂ} (hk : k ≠ 0) (him : 0 ≤ k.im) : wF k ≠ 0 := by
  rw [wF_eq_neg_sq hk, neg_ne_zero]
  exact pow_ne_zero _ (wg_ne_zero hk him)

lemma wq_zero : wq 0 = -I / 2 := by
  have hb : ∀ k : ℂ, ‖k‖ ≤ 1 →
      ‖exp (I * k) - (1 + I * k + (I * k) ^ 2 / 2)‖ ≤ ‖k‖ ^ 3 := by
    intro k hk1
    have h := Complex.exp_bound (x := I * k) (by rw [norm_mul, norm_I, one_mul]; exact hk1)
      (n := 3) (by norm_num)
    have hs : ∑ m ∈ Finset.range 3, (I * k) ^ m / (m.factorial : ℂ) =
        1 + I * k + (I * k) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hs, norm_mul, norm_I, one_mul] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have hlim0 : Tendsto (fun k => wg k / k) (𝓝[≠] 0) (𝓝 (-I / 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun k : ℂ => ‖k‖) (𝓝[≠] 0) (𝓝 0))
    · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin] with k hk1 hk0
      rw [mem_closedBall_zero_iff] at hk1
      have hk0 : k ≠ 0 := hk0
      have e : wg k / k - -I / 2 =
          I * (exp (I * k) - (1 + I * k + (I * k) ^ 2 / 2)) / k ^ 2 := by
        rw [wg_ne hk0]
        linear_combination (k * k⁻¹ ^ 2 + I * k ^ 2 * k⁻¹ ^ 2 / 2) * I_mul_I -
          (k⁻¹ + I / 2 * (k * k⁻¹ + 1)) * mul_inv_cancel₀ hk0
      have hkpos : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk0) 2
      rw [e, norm_div, norm_mul, norm_I, one_mul, norm_pow, div_le_iff₀ hkpos]
      calc _ ≤ ‖k‖ ^ 3 := hb k hk1
        _ = ‖k‖ * ‖k‖ ^ 2 := by ring
    · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto wq (𝓝[≠] 0) (𝓝 (wq 0)) :=
    (wq_diff.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (hlim0.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (wq_ne hk).symm

lemma wG_zero : wG 0 = 1 / 4 := by
  rw [wG, wq_zero]
  linear_combination (-1 / 4 : ℂ) * I_sq

/-- The witness satisfies every hypothesis of `levinson_count_even_threshold` with `m = 2`, a
continuous argument exists, and the count gives `θ(∞) - θ(0+) = π`. -/
example : ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
    (∀ k : ℝ, 0 < k → wF k = ‖wF k‖ * exp (θ k * I)) ∧
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧ θ₁ - θ₀ = π := by
  have hreal : ∀ k : ℝ, 0 < k → wF k ≠ 0 := fun k hk =>
    wF_ne_zero (ofReal_ne_zero.mpr hk.ne') (by simp)
  have hFc : Continuous wF := (continuous_pow 2).mul wG_diff.continuous
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_arg_Ioi wF
    (hFc.comp continuous_ofReal).continuousOn hreal
  have hopen : {k : ℂ | 0 < k.im ∧ wF k = 0} = ∅ := by
    ext k
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hk
    exact wF_ne_zero (fun h => by rw [h] at hk; simp at hk) hk.le
  obtain ⟨θ₀, θ₁, h0, h1, hd⟩ := levinson_count_even_threshold wF wG 2 (Or.inr rfl) wG_diff
    (fun k => rfl) (by rw [wG_zero]; norm_num) wF_sym wF_lim (by rw [hopen]; exact finite_empty)
    (fun k hk h => (wF_ne_zero (fun h0 => by rw [h0] at hk; simp at hk) hk.le h).elim)
    hreal θ hθc hθ
  refine ⟨θ, hθc, hθ, θ₀, θ₁, h0, h1, ?_⟩
  have hclosed : {k : ℂ | 0 ≤ k.im ∧ wF k = 0} = {0} := by
    ext k
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hk, hF⟩
      by_contra h0
      exact wF_ne_zero h0 hk hF
    · rintro rfl
      exact ⟨by simp, wF_zero⟩
  rw [hd, hclosed, ncard_singleton]
  simp

end Coelestis.AdvancedQuantum.LevinsonThresholdOrderTest
