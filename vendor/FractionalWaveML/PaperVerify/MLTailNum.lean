import PaperVerify.MLTailDelta
import PaperVerify.MLTailGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Numerical lemmas for prop:tail

* `log_le_sqrt`: `log Q ≤ 0.158 √Q` for `Q ≥ 2500`; hence `log² Q ≤ 0.025 Q`;
* `exp_802`: `e^{8.02} ≤ 4900`;
* bounds for `γ(ε)`, `tan γ`, `cos γ`, `Γ(1+ε)` for `0 < ε ≤ 0.01`;
* bounds for `x = X ε Q`. -/

open Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma exp_one_gt : (2.718 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma exp_one_lt : Real.exp 1 < 2.7183 := by
  have := Real.exp_one_lt_d9; linarith

lemma log_2500_le : Real.log 2500 ≤ 7.9 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp 7.9 = Real.exp 1 ^ 7 * Real.exp 0.9 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.9) (by norm_num)
  have h3 : (2.718 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by gcongr; exact exp_one_gt.le
  rw [h1]
  have : (2500 : ℝ) ≤ 2.718 ^ 7 * (1 + 0.9 + 0.9 ^ 2 / 2) := by norm_num
  nlinarith [Real.exp_pos 0.9, pow_pos (Real.exp_pos 1) 7]

/-- `log Q ≤ 0.158 √Q` for `Q ≥ 2500`. -/
theorem log_le_sqrt {Q : ℝ} (hQ : 2500 ≤ Q) : Real.log Q ≤ 0.158 * Real.sqrt Q := by
  set t := Q / 2500 with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ (by norm_num)]; linarith
  have hQt : Q = 2500 * t := by rw [ht]; ring
  have hst : Real.sqrt t ≥ 1 := by rw [ge_iff_le, Real.one_le_sqrt]; exact ht1
  have hlogt : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt t)
    have e : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt (by linarith)]; ring
    rw [e]; linarith
  have hsQ : Real.sqrt Q = 50 * Real.sqrt t := by
    rw [hQt, Real.sqrt_mul (by norm_num), show (2500 : ℝ) = 50 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsQ, hQt, Real.log_mul (by norm_num) (by linarith)]
  have := log_2500_le
  nlinarith

theorem log_sq_le {Q : ℝ} (hQ : 2500 ≤ Q) : Real.log Q ^ 2 ≤ 0.025 * Q := by
  have h := log_le_sqrt hQ
  have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hs : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt (by linarith)
  calc Real.log Q ^ 2 ≤ (0.158 * Real.sqrt Q) ^ 2 := by gcongr
    _ = 0.024964 * Q := by rw [mul_pow, hs]; norm_num
    _ ≤ 0.025 * Q := by nlinarith

lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [le_div_iff₀ (by linarith)]
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- `e^{8.02} ≤ 4900`. -/
theorem exp_802 : Real.exp 8.02 ≤ 4900 := by
  have h1 : Real.exp 8.02 = Real.exp 1 ^ 8 * Real.exp 0.02 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h2 := exp_le_inv_one_sub (x := 0.02) (by norm_num)
  have h3 : Real.exp 1 ^ 8 ≤ (2.7183 : ℝ) ^ 8 := by gcongr; exact exp_one_lt.le
  rw [h1]
  have : (2.7183 : ℝ) ^ 8 * (1 / (1 - 0.02)) ≤ 4900 := by norm_num
  nlinarith [Real.exp_pos 0.02, pow_pos (Real.exp_pos 1) 8]

/-! ### `γ(ε)` for `0 < ε ≤ 0.01` -/

lemma gam_le {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : gam e ≤ 1.5871 * e := by
  unfold gam
  rw [div_le_iff₀ (by linarith)]
  have := Real.pi_lt_d4
  nlinarith [mul_nonneg he0 (sub_nonneg.2 he)]

lemma gam_ge {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : π * e / 2 ≤ gam e := by
  unfold gam
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  have := Real.pi_pos
  nlinarith [mul_nonneg this.le he0]

lemma gam_nonneg {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : 0 ≤ gam e := by
  unfold gam; have := Real.pi_pos; apply div_nonneg <;> nlinarith

lemma cos_gam_ge {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : 0.9998 ≤ Real.cos (gam e) := by
  have h1 := gam_le he0 he
  have h0 := gam_nonneg he0 he
  have := Real.one_sub_sq_div_two_le_cos (x := gam e)
  nlinarith

lemma tan_gam_le {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : Real.tan (gam e) ≤ 1.6 * e := by
  have h1 := gam_le he0 he
  have h0 := gam_nonneg he0 he
  have hc := cos_gam_ge he0 he
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  have := Real.sin_le h0
  nlinarith

lemma tan_gam_ge {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.01) : π * e / 2 ≤ Real.tan (gam e) := by
  have h0 := gam_nonneg he0 he
  have h1 := gam_le he0 he
  have := Real.le_tan h0 (by have := Real.pi_gt_three; linarith)
  linarith [gam_ge he0 he]

/-- `Γ(1+ε) ≥ 1 - 1.6 ε`. -/
lemma Gamma_one_add_ge {e : ℝ} (he0 : 0 ≤ e) : 1 - 1.6 * e ≤ Real.Gamma (1 + e) := by
  rcases he0.eq_or_lt with h | h
  · subst h; simp
  have hs := Real.convexOn_Gamma.slope_mono_adjacent (x := 1 / 2) (y := 1) (z := 1 + e)
    (by norm_num) (by simp; linarith) (by norm_num) (by linarith)
  rw [Real.Gamma_one, Real.Gamma_one_half_eq] at hs
  have hsq : Real.sqrt π ≤ 1.8 := by
    rw [show (1.8 : ℝ) = Real.sqrt (1.8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by have := Real.pi_lt_d2; nlinarith)
  rw [show (1 + e - 1) = e by ring, le_div_iff₀ h] at hs
  have : (1 - Real.sqrt π) / (1 - 1 / 2) ≥ -1.6 := by
    rw [ge_iff_le, le_div_iff₀ (by norm_num)]; linarith
  nlinarith

lemma Gamma_ge_inv {e : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) : 0.98 / e ≤ Real.Gamma e := by
  have h := Real.Gamma_add_one he0.ne'
  have h2 := Gamma_one_add_ge he0.le
  rw [div_le_iff₀ he0]
  rw [add_comm, h] at h2
  nlinarith

/-! ### `x = X ε Q` -/

lemma X_le {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 1 ≤ Q) : X e Q ≤ 1.0003 * Q := by
  have hc := cos_gam_ge he0.le he
  have hρ : 1 ≤ Q / Real.cos (gam e) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [Real.cos_le_one (gam e)]
  unfold X
  calc (Q / Real.cos (gam e)) ^ (1 - e) ≤ (Q / Real.cos (gam e)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
    _ = Q / Real.cos (gam e) := Real.rpow_one _
    _ ≤ 1.0003 * Q := by rw [div_le_iff₀ (by linarith)]; nlinarith

lemma X_ge_rpow {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 1 ≤ Q) : Q ^ (1 - e) ≤ X e Q := by
  have hc := cos_gam_ge he0.le he
  unfold X
  refine Real.rpow_le_rpow (by linarith) ?_ (by linarith)
  rw [le_div_iff₀ (by linarith)]; nlinarith [Real.cos_le_one (gam e)]

lemma X_ge_sqrt {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 1 ≤ Q) : Real.sqrt Q ≤ X e Q := by
  refine le_trans ?_ (X_ge_rpow he0 he hQ)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- `x ≥ 0.96 Q` when `ε log Q ≤ 0.04`. -/
lemma X_ge {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 1 ≤ Q) (hl : e * Real.log Q ≤ 0.04) :
    0.96 * Q ≤ X e Q := by
  refine le_trans ?_ (X_ge_rpow he0 he hQ)
  have hQ0 : 0 < Q := by linarith
  rw [Real.rpow_def_of_pos hQ0, show Real.log Q * (1 - e) = Real.log Q + -(e * Real.log Q) by ring,
    Real.exp_add, Real.exp_log hQ0]
  have := Real.add_one_le_exp (-(e * Real.log Q))
  nlinarith

end PaperVerify.MLTail
