/-
  虚轴零点论文 (eq:deltacrude)：对 3/5 ≤ α < 1、x > 0，
      (1/Γ(α)) (2Γ(2α)/x + Γ(3α)/(c x²)) ≤ 2/x + 6.48/x²，  c = -cos(πα)。
  所用事实：Γ(α) ≥ 1，Γ(2α) ≤ 1，Γ(3α) ≤ 2（由 Γ 的凸性），c ≥ cos(2π/5) = (√5-1)/4 > 0.309。
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Jensen

open Real Set

namespace PaperVerify.MLZeros

lemma Gamma_three : Real.Gamma 3 = 2 := by
  have h := Real.Gamma_nat_eq_factorial 2
  have e : ((2:ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [e] at h
  rw [h]; norm_num [Nat.factorial]

lemma Gamma_ge_one_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 1 ≤ Real.Gamma a := by
  have h := Real.convexOn_Gamma.le_left_of_right_le (x := a) (y := 2) (z := 1)
    (show a ∈ Ioi (0:ℝ) from ha0) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (by rw [openSegment_eq_Ioo (by linarith : a < 2)]; exact ⟨ha1, by norm_num⟩)
    (by rw [Real.Gamma_two, Real.Gamma_one])
  rwa [Real.Gamma_one] at h

lemma Gamma_le_one_of_mem {a : ℝ} (ha : a ∈ Icc (1:ℝ) 2) : Real.Gamma a ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Ioi 0 by norm_num) ha
  rwa [Real.Gamma_one, Real.Gamma_two, max_self] at h

lemma Gamma_le_two_of_mem {a : ℝ} (ha : a ∈ Icc (1:ℝ) 3) : Real.Gamma a ≤ 2 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show (3:ℝ) ∈ Ioi 0 by norm_num) ha
  rwa [Real.Gamma_one, Gamma_three, max_eq_right (by norm_num : (1:ℝ) ≤ 2)] at h

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma c_lower {α : ℝ} (hα : 3/5 ≤ α) (hα1 : α < 1) : 0.309 < -Real.cos (π * α) := by
  have hpi := Real.pi_pos
  have e : -Real.cos (π * α) = Real.cos (π - π * α) := by rw [Real.cos_pi_sub]
  rw [e]
  have hmono : Real.cos (2 * π / 5) ≤ Real.cos (π - π * α) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hs : (2.236 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [cos_two_pi_div_five] at hmono
  linarith

/-- **(eq:deltacrude)** -/
theorem delta_crude {α x : ℝ} (hα : 3/5 ≤ α) (hα1 : α < 1) (hx : 0 < x) :
    (1 / Real.Gamma α) * (2 * Real.Gamma (2 * α) / x
        + Real.Gamma (3 * α) / (-Real.cos (π * α) * x ^ 2))
      ≤ 2 / x + 6.48 / x ^ 2 := by
  set c := -Real.cos (π * α) with hc
  have hc0 := c_lower hα hα1
  have hcpos : 0 < c := by linarith
  have hG1 : 1 ≤ Real.Gamma α := Gamma_ge_one_of_lt_one (by linarith) hα1
  have hG2 : Real.Gamma (2 * α) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  have hG3 : Real.Gamma (3 * α) ≤ 2 := Gamma_le_two_of_mem ⟨by linarith, by linarith⟩
  have hG2p : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hG3p : 0 < Real.Gamma (3 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hx2 : 0 < x ^ 2 := by positivity
  set A := 2 * Real.Gamma (2 * α) / x + Real.Gamma (3 * α) / (c * x ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hA1 : 2 * Real.Gamma (2 * α) / x ≤ 2 / x := by
    apply div_le_div_of_nonneg_right _ hx.le; linarith
  have hA2 : Real.Gamma (3 * α) / (c * x ^ 2) ≤ 6.48 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hx2]
    have : Real.Gamma (3 * α) * x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
    nlinarith
  have hAle : A ≤ 2 / x + 6.48 / x ^ 2 := by rw [hA]; linarith
  have hinv : 1 / Real.Gamma α ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hG1
  calc 1 / Real.Gamma α * A ≤ 1 * A := mul_le_mul_of_nonneg_right hinv hA0
    _ = A := one_mul A
    _ ≤ _ := hAle

end PaperVerify.MLZeros
