/-
  虚轴零点论文 prop:tail 中的代数论证与数值常数核对：
  * Step 4 唯一性论证的抽象代数部分（`uniqueness_algebra`）及其常数；
  * Step 1：Q > 2514 ⇒ x ≥ Q^{3/5} ≥ 109 ⇒ |δ| ≤ 2/x + 6.48/x² ≤ 0.019；
  * Step 2：Q ↦ 0.01586 Q − log(100.5 Q) 在 Q ≥ 2514 上 ≥ 27；
  * Step 6：单调性论证中的常数。
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open Real

namespace PaperVerify.MLZeros

/-- **Step 4（抽象形式）**：设 `ΛQ < 1`，
  `|ΔQ| ≤ Λε|Δε| + ΛQ|ΔQ|`，`κε|Δε| − κQ|ΔQ| ≤ Λε|Δε| + ΛQ|ΔQ|`，
  且 `κε − Λε − (κQ + ΛQ)Λε/(1 − ΛQ) > 0`，则 `Δε = ΔQ = 0`。 -/
theorem uniqueness_algebra {dε dQ Λε ΛQ κε κQ : ℝ} (hdε : 0 ≤ dε) (hdQ : 0 ≤ dQ)
    (hΛε : 0 ≤ Λε) (hΛQ0 : 0 ≤ ΛQ) (hΛQ : ΛQ < 1) (hκQ : 0 ≤ κQ)
    (h1 : dQ ≤ Λε * dε + ΛQ * dQ) (h2 : κε * dε - κQ * dQ ≤ Λε * dε + ΛQ * dQ)
    (hbr : 0 < κε - Λε - (κQ + ΛQ) * Λε / (1 - ΛQ)) : dε = 0 ∧ dQ = 0 := by
  have h1' : dQ ≤ Λε / (1 - ΛQ) * dε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
  have h3 : (κε - Λε - (κQ + ΛQ) * Λε / (1 - ΛQ)) * dε ≤ 0 := by
    have : (κQ + ΛQ) * dQ ≤ (κQ + ΛQ) * (Λε / (1 - ΛQ) * dε) :=
      mul_le_mul_of_nonneg_left h1' (by linarith)
    have e : (κQ + ΛQ) * (Λε / (1 - ΛQ) * dε) = (κQ + ΛQ) * Λε / (1 - ΛQ) * dε := by ring
    nlinarith
  have hε : dε = 0 := by
    by_contra hne
    have hpos : 0 < dε := lt_of_le_of_ne hdε (Ne.symm hne)
    nlinarith
  refine ⟨hε, ?_⟩
  rw [hε, mul_zero] at h1'
  linarith

/-- Step 4 的常数：Λε ≤ 0.63，ΛQ ≤ 2·10⁻⁶，κε ≥ 3950，κQ ≤ 0.007 时括号为正。 -/
theorem uniqueness_constants {Λε ΛQ κε κQ : ℝ} (hΛε0 : 0 ≤ Λε) (hΛε : Λε ≤ 0.63)
    (hΛQ0 : 0 ≤ ΛQ) (hΛQ : ΛQ ≤ 2e-6) (hκε : 3950 ≤ κε) (hκQ0 : 0 ≤ κQ) (hκQ : κQ ≤ 0.007) :
    (κQ + ΛQ) * Λε / (1 - ΛQ) ≤ 0.01 ∧ 0 < κε - Λε - (κQ + ΛQ) * Λε / (1 - ΛQ) := by
  have hd : 0 < 1 - ΛQ := by linarith
  have h : (κQ + ΛQ) * Λε / (1 - ΛQ) ≤ 0.01 := by
    rw [div_le_iff₀ hd]
    have : (κQ + ΛQ) * Λε ≤ (0.007 + 2e-6) * 0.63 := by
      apply mul_le_mul (by linarith) hΛε hΛε0 (by norm_num)
    nlinarith
  exact ⟨h, by linarith⟩

/-- Step 1：Q > 2514，ρ ≥ Q，α ≥ 3/5 ⇒ x = ρ^α ≥ 109。 -/
theorem step1_x_ge {Q ρ α : ℝ} (hQ : 2514 < Q) (hρ : Q ≤ ρ) (hα : 3/5 ≤ α) (hα1 : α ≤ 1) :
    109 ≤ ρ ^ α := by
  have hρ1 : 1 ≤ ρ := by linarith
  have h1 : ρ ^ (3/5 : ℝ) ≤ ρ ^ α := Real.rpow_le_rpow_of_exponent_le hρ1 hα
  have h2 : (109 : ℝ) ≤ (2514 : ℝ) ^ (3/5 : ℝ) := by
    -- 109^5 ≤ 2514^3
    have hpow : (109 : ℝ) ^ (5 : ℝ) ≤ ((2514 : ℝ) ^ (3/5 : ℝ)) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num)).mp hpow
  have h3 : (2514 : ℝ) ^ (3/5 : ℝ) ≤ ρ ^ (3/5 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  linarith

/-- Step 1：x ≥ 109 ⇒ 2/x + 6.48/x² ≤ 0.019。 -/
theorem step1_delta {x : ℝ} (hx : 109 ≤ x) : 2 / x + 6.48 / x ^ 2 ≤ 0.019 := by
  have hx0 : 0 < x := by linarith
  have h1 : 2 / x ≤ 2 / 109 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have h2 : 6.48 / x ^ 2 ≤ 6.48 / 109 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 2)
  have : (2 : ℝ) / 109 + 6.48 / 109 ^ 2 ≤ 0.019 := by norm_num
  linarith

/-- Step 2：Q ≥ 2514 ⇒ 0.01586 Q − log(100.5 Q) ≥ 27。 -/
theorem step2_h_ge {Q : ℝ} (hQ : 2514 ≤ Q) : 27 ≤ 0.01586 * Q - Real.log (100.5 * Q) := by
  have hQ0 : 0 < Q := by linarith
  -- log(100.5·Q) = log(100.5·2514) + log(Q/2514)
  have hsplit : Real.log (100.5 * Q) = Real.log (100.5 * 2514) + Real.log (Q / 2514) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have hlog1 : Real.log (100.5 * 2514) ≤ 18 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_le_log (by norm_num)
    norm_num
  have hl2 := Real.log_two_lt_d9
  have hlog2 : Real.log (Q / 2514) ≤ Q / 2514 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have : (Q - 2514) * (0.01586 - 1 / 2514) ≥ 0 := mul_nonneg (by linarith) (by norm_num)
  rw [hsplit]
  nlinarith

/-- Step 6 的常数。 -/
theorem step6_constants : (11.1 : ℝ) ≤ π / 2 * 7.75 - 1 ∧ (69.7 : ℝ) ≤ (2 * π - 0.002) * 11.1 ∧
    (67.6 : ℝ) ≤ 69.7 - 2.07 ∧ (12.32 : ℝ) / 1.587 ≥ 7.75 := by
  have hπ := Real.pi_gt_d6
  refine ⟨by linarith, by nlinarith, by norm_num, by norm_num⟩

end PaperVerify.MLZeros
