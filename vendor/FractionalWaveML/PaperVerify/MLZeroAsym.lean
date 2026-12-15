import PaperVerify.MLZeroTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # ML zeros paper: Step 6 of prop:tail (monotonicity) and the asymptotics of thm:main

* `step6`: if the modulus function is increasing in `ε` and grows in `Q` faster than the
  bounds at the two zeros allow, then `ε_{k+1} < ε_k`.
* `asym_y`: from `y_k + log y_k = 2 log k + c + o(1)` (with `y_k` bounded below) we get
  `y_k = 2 log k - log log k + c - log 2 + o(1)`.
* `asym_alpha`: with `ε_k = y_k/(π²k)` and `π²kε_k = log(2πk/ε_k) + o(1)` this is eq:asym:
  `1 - α_k = (2 log k - log log k + 3 log π + o(1))/(π²k)`. -/

open Real Filter Topology

namespace PaperVerify.MLZero

/-- **prop:tail, Step 6** (abstract): `ε_{k+1} < ε_k`. -/
theorem step6 {h : ℝ → ℝ → ℝ} {e₁ e₂ Q₁ Q₂ A₁ A₂ c : ℝ}
    (hmono : e₁ ≤ e₂ → h e₁ Q₂ ≤ h e₂ Q₂) (hQ : h e₁ Q₁ + c * (Q₂ - Q₁) ≤ h e₁ Q₂)
    (h₁ : |h e₁ Q₁| ≤ A₁) (h₂ : |h e₂ Q₂| ≤ A₂) (hbig : A₁ + A₂ < c * (Q₂ - Q₁)) : e₂ < e₁ := by
  by_contra hle
  push Not at hle
  have := hmono hle
  have a := neg_abs_le (h e₁ Q₁)
  have b := le_abs_self (h e₂ Q₂)
  linarith

/-- the last step of the proof of eq:asym. -/
theorem asym_y {y : ℕ → ℝ} {c c₀ : ℝ} (hc₀ : 0 < c₀) (hy0 : ∀ᶠ k in atTop, c₀ ≤ y k)
    (hrel : Tendsto (fun k : ℕ => y k + Real.log (y k) - 2 * Real.log k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => y k - (2 * Real.log k - Real.log (Real.log k) + c - Real.log 2))
      atTop (𝓝 0) := by
  -- `L_k = 2 log k → ∞`
  have hL : Tendsto (fun k : ℕ => 2 * Real.log k) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  -- step 1: `y_k / (2 log k) → 1`
  set r : ℕ → ℝ := fun k => y k + Real.log (y k) - 2 * Real.log k
  have hr : Tendsto r atTop (𝓝 c) := hrel
  -- bounds: `y - L = r - log y`, and `log c₀ ≤ log y ≤ log (L + C)`
  have hrb : ∀ᶠ k in atTop, |r k - c| ≤ 1 := by
    have := Metric.tendsto_nhds.1 hr 1 one_pos
    filter_upwards [this] with k hk
    rw [Real.dist_eq] at hk; exact hk.le
  have hratio : Tendsto (fun k : ℕ => y k / (2 * Real.log k)) atTop (𝓝 1) := by
    -- `y ≤ L + (c + 1) - log c₀` and `y ≥ L + c - 1 - log y ≥ L + c - 1 - y/2 ...`
    -- use `log y ≤ √y` hence `|y - L| ≤ C + √y`
    have hupper : ∀ᶠ k : ℕ in atTop, y k ≤ 2 * Real.log k + (c + 1 - Real.log c₀) := by
      filter_upwards [hrb, hy0] with k hk hy
      have := Real.log_le_log hc₀ hy
      have := (abs_le.1 hk).2
      simp only [r] at this; linarith
    -- `log y ≤ y/2` eventually... instead use `log y ≤ log(L + C)` and `log(L+C)/L → 0`
    set C := c + 1 - Real.log c₀
    have hlogL : Tendsto (fun k : ℕ => Real.log (2 * Real.log k + |C| + 1) / (2 * Real.log k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.log (t + (|C| + 1)) / t) atTop (𝓝 0) := by
        have := (Real.isLittleO_log_id_atTop).comp_tendsto (tendsto_atTop_add_const_right _ (|C| + 1) tendsto_id)
        have h2 := this.tendsto_div_nhds_zero
        have h3 : Tendsto (fun t : ℝ => (t + (|C| + 1)) / t) atTop (𝓝 1) := by
          have : Tendsto (fun t : ℝ => 1 + (|C| + 1) * t⁻¹) atTop (𝓝 (1 + (|C| + 1) * 0)) :=
            tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul _)
          rw [mul_zero, add_zero] at this
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          field_simp
        have := h2.mul h3
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-(|C| + 1))] with t ht ht'
        simp only [Function.comp, id]
        have : t + (|C| + 1) ≠ 0 := by linarith
        field_simp
      have := h1.comp hL
      refine this.congr' (Eventually.of_forall fun k => ?_)
      simp only [Function.comp]; ring_nf
    have hlogy : ∀ᶠ k : ℕ in atTop, |Real.log (y k)| ≤ Real.log (2 * Real.log k + |C| + 1) + |Real.log c₀| := by
      filter_upwards [hupper, hy0, hL.eventually_ge_atTop 1] with k hu hy hL1
      have hyp : 0 < y k := lt_of_lt_of_le hc₀ hy
      rw [abs_le]; constructor
      · have := Real.log_le_log hc₀ hy
        have : 0 ≤ Real.log (2 * Real.log k + |C| + 1) := Real.log_nonneg (by have := abs_nonneg C; linarith)
        have := neg_abs_le (Real.log c₀); linarith
      · have := Real.log_le_log hyp (show y k ≤ 2 * Real.log k + |C| + 1 by
          have := le_abs_self C; linarith)
        have := abs_nonneg (Real.log c₀); linarith
    -- now `|y/L - 1| ≤ (|r - c| + |c| + |log y|)/L → 0`
    have hsmall : Tendsto (fun k : ℕ => (1 + |c| + (Real.log (2 * Real.log k + |C| + 1) + |Real.log c₀|)) /
        (2 * Real.log k)) atTop (𝓝 0) := by
      have a : Tendsto (fun k : ℕ => (1 + |c| + |Real.log c₀|) / (2 * Real.log k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hL
      have := a.add hlogL
      rw [add_zero] at this
      refine this.congr' (Eventually.of_forall fun k => ?_)
      simp only; ring
    have hdiff : Tendsto (fun k : ℕ => y k / (2 * Real.log k) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hsmall
      filter_upwards [hrb, hlogy, hL.eventually_gt_atTop 0] with k hk hly hLp
      have hl0 : Real.log k ≠ 0 := by intro h0; rw [h0] at hLp; simp at hLp
      rw [Real.norm_eq_abs, show y k / (2 * Real.log k) - 1 = (r k - Real.log (y k)) / (2 * Real.log k) by
        simp only [r]; field_simp; ring, abs_div, abs_of_pos hLp]
      gcongr
      calc |r k - Real.log (y k)| ≤ |r k| + |Real.log (y k)| := abs_sub _ _
        _ ≤ (1 + |c|) + (Real.log (2 * Real.log k + |C| + 1) + |Real.log c₀|) := by
            gcongr
            calc |r k| = |(r k - c) + c| := by ring_nf
              _ ≤ |r k - c| + |c| := abs_add_le _ _
              _ ≤ 1 + |c| := by linarith
        _ = _ := by ring
    have := hdiff.const_add 1
    rw [add_zero] at this
    exact this.congr' (Eventually.of_forall fun k => by ring)
  -- step 2: `log y - log(2 log k) → 0`
  have hlog : Tendsto (fun k : ℕ => Real.log (y k) - Real.log (2 * Real.log k)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [hy0, hL.eventually_gt_atTop 0] with k hy hLp
    simp only [Function.comp]
    rw [Real.log_div (lt_of_lt_of_le hc₀ hy).ne' hLp.ne']
  -- conclude
  have := (hr.sub_const c).sub hlog
  rw [sub_self, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 < Real.log k := Real.log_pos hk1
  rw [Real.log_mul (by norm_num) hlk.ne']
  simp only [r]; ring

/-- **eq:asym** (the last part of the proof of thm:main): if `ε_k > 0`,
`π²kε_k = log(2πk/ε_k) + o(1)` and `π²kε_k` is bounded below by a positive constant, then
`π²k(1-α_k) - (2 log k - log log k + 3 log π) → 0` (with `1 - α_k = ε_k`). -/
theorem asym_alpha {ε : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hε : ∀ᶠ k in atTop, 0 < ε k)
    (hlow : ∀ᶠ k in atTop, c₀ ≤ π ^ 2 * k * ε k)
    (hmod : Tendsto (fun k : ℕ => π ^ 2 * k * ε k - Real.log (2 * π * k / ε k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => π ^ 2 * k * ε k - (2 * Real.log k - Real.log (Real.log k) + 3 * Real.log π))
      atTop (𝓝 0) := by
  set y : ℕ → ℝ := fun k => π ^ 2 * k * ε k
  have hrel : Tendsto (fun k : ℕ => y k + Real.log (y k) - 2 * Real.log k) atTop
      (𝓝 (Real.log 2 + 3 * Real.log π)) := by
    have := hmod.const_add (Real.log 2 + 3 * Real.log π)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hε, eventually_gt_atTop 0] with k hk hk0
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    have hπ := Real.pi_pos
    have e1 : Real.log (2 * π * k / ε k) = Real.log 2 + Real.log π + Real.log k - Real.log (ε k) := by
      rw [Real.log_div (by positivity) hk.ne', Real.log_mul (by positivity) hkr.ne',
        Real.log_mul (by norm_num) hπ.ne']
    have e2 : Real.log (y k) = 2 * Real.log π + Real.log k + Real.log (ε k) := by
      simp only [y]
      rw [Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) hkr.ne', Real.log_pow]
      push_cast; ring
    rw [e1, e2]; simp only [y]; ring
  have := asym_y hc₀ hlow hrel
  refine this.congr' (Eventually.of_forall fun k => ?_)
  simp only [y]; ring

end PaperVerify.MLZero
