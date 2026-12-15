/-
  论文：Purely imaginary zeros of the Mittag-Leffler function and the backward problem
        for time-fractional Schrödinger equations
  文件：山本昌宏研究/投稿稿件2_虚轴零点/manuscript_ML_imaginary_zeros_v3b.tex

  本文件形式化：
    * Lemma `lem:D`：`c x² ≤ |D(r)| ≤ (x + r^α)²`，其中 D(r) = (z - a)(z - b)，
      z = -ix，a = r^α e^{iπα}，b = r^α e^{-iπα}，c = -cos πα。
      这里把 r^α 记为 ρ ≥ 0，把 πα 记为 θ ∈ [π/2, π]；论文中 α ∈ [3/5, 1)，θ = πα 落在此范围。
      另证 D 的两种写法一致：(z - a)(z - b) = ρ² - 2zρ cos θ + z²。
    * Lemma `lem:mono` 证明中的初等不等式部分：在
        ∂_ε h = πQ sec²γ/(2α²) - ψ(ε) + log ρ - (π/(2α)) tan γ - 1/α
      中，已知 -ψ(ε) > 0、log ρ ≥ 0、v = tan γ ≥ 0、3/5 ≤ α ≤ 1、Q ≥ 2 时，
      推出 ∂_ε h ≥ πQ/2 - 3 > 0。
      （∂_ε h 的求导公式和 digamma 在 (0,1] 上为负这两步不在本文件范围内。）
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Basic

open Real

namespace PaperVerify.MLZeros

/-! ## Lemma `lem:D` -/

/-- `D` 的因式分解：`(z - a)(z - b) = ρ² - 2 z ρ cos θ + z²`。 -/
theorem D_factor (x ρ θ : ℝ) :
    let z : ℂ := ⟨0, -x⟩
    let a : ℂ := ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩
    let b : ℂ := ⟨ρ * Real.cos θ, -(ρ * Real.sin θ)⟩
    (z - a) * (z - b) = (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos θ : ℂ) + z ^ 2 := by
  intro z a b
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  apply Complex.ext
  · simp only [z, a, b, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.re_ofNat,
      Complex.im_ofNat]
    nlinarith [hcs]
  · simp only [z, a, b, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.re_ofNat,
      Complex.im_ofNat]
    ring

/-- **Lemma `lem:D`.** 对 `x > 0`、`ρ ≥ 0`、`θ ∈ [π/2, π]`：
`(-cos θ) x² ≤ |(z - a)(z - b)| ≤ (x + ρ)²`。 -/
theorem lemD (x ρ θ : ℝ) (hx : 0 < x) (hρ : 0 ≤ ρ) (hθ1 : π / 2 ≤ θ) (hθ2 : θ ≤ π) :
    let z : ℂ := ⟨0, -x⟩
    let a : ℂ := ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩
    let b : ℂ := ⟨ρ * Real.cos θ, -(ρ * Real.sin θ)⟩
    (-Real.cos θ) * x ^ 2 ≤ ‖(z - a) * (z - b)‖ ∧ ‖(z - a) * (z - b)‖ ≤ (x + ρ) ^ 2 := by
  intro z a b
  set c := Real.cos θ with hc_def
  set s := Real.sin θ with hs_def
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθ2
  have hc0 : c ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith [Real.pi_pos])
  have hs1 : s ≤ 1 := Real.sin_le_one θ
  -- |z - a|² 与 |z - b|²
  have hA : ‖z - a‖ ^ 2 = (ρ * c) ^ 2 + (x + ρ * s) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, a, Complex.sub_re, Complex.sub_im]
    ring
  have hB : ‖z - b‖ ^ 2 = (ρ * c) ^ 2 + (x - ρ * s) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, b, Complex.sub_re, Complex.sub_im]
    ring
  have hxρ : 0 ≤ x + ρ := by linarith
  have hAeq : (ρ * c) ^ 2 + (x + ρ * s) ^ 2 = x ^ 2 + 2 * x * ρ * s + ρ ^ 2 := by
    linear_combination ρ ^ 2 * hcs
  have hBeq : (ρ * c) ^ 2 + (x - ρ * s) ^ 2 = x ^ 2 - 2 * x * ρ * s + ρ ^ 2 := by
    linear_combination ρ ^ 2 * hcs
  have hxρs : 0 ≤ x * ρ * s := mul_nonneg (mul_nonneg hx.le hρ) hs0
  have hxρs1 : x * ρ * s ≤ x * ρ := by
    have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hx.le hρ); linarith
  -- 下界：|z - a| ≥ x，|z - b| ≥ (-c) x
  have hA_lo : x ≤ ‖z - a‖ := by
    have : x ^ 2 ≤ ‖z - a‖ ^ 2 := by rw [hA, hAeq]; nlinarith [sq_nonneg ρ]
    exact (pow_le_pow_iff_left₀ hx.le (norm_nonneg _) (by norm_num)).mp this
  have hB_lo : (-c) * x ≤ ‖z - b‖ := by
    have : ((-c) * x) ^ 2 ≤ ‖z - b‖ ^ 2 := by
      rw [hB]
      -- ‖z-b‖² - c²x² = (ρ - x s)²
      have : (ρ * c) ^ 2 + (x - ρ * s) ^ 2 - ((-c) * x) ^ 2 = (ρ - x * s) ^ 2 := by
        linear_combination (ρ ^ 2 - x ^ 2) * hcs
      nlinarith [sq_nonneg (ρ - x * s)]
    exact (pow_le_pow_iff_left₀ (by nlinarith) (norm_nonneg _) (by norm_num)).mp this
  -- 上界：|z - a|, |z - b| ≤ x + ρ
  have hA_hi : ‖z - a‖ ≤ x + ρ := by
    have : ‖z - a‖ ^ 2 ≤ (x + ρ) ^ 2 := by
      rw [hA, hAeq]; nlinarith [hxρs1]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hxρ (by norm_num)).mp this
  have hB_hi : ‖z - b‖ ≤ x + ρ := by
    have : ‖z - b‖ ^ 2 ≤ (x + ρ) ^ 2 := by
      rw [hB, hBeq]; nlinarith [hxρs, mul_nonneg hx.le hρ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hxρ (by norm_num)).mp this
  rw [norm_mul]
  constructor
  · calc (-c) * x ^ 2 = x * ((-c) * x) := by ring
      _ ≤ ‖z - a‖ * ‖z - b‖ :=
          mul_le_mul hA_lo hB_lo (by nlinarith) (norm_nonneg _)
  · calc ‖z - a‖ * ‖z - b‖ ≤ (x + ρ) * (x + ρ) :=
          mul_le_mul hA_hi hB_hi (norm_nonneg _) hxρ
      _ = (x + ρ) ^ 2 := by ring

/-! ## Lemma `lem:mono` 的初等不等式 -/

/-- **Lemma `lem:mono`（初等部分）.** 设 `3/5 ≤ α ≤ 1`、`Q ≥ 2`、`v = tan γ ≥ 0`、
`negψ = -ψ(ε) > 0`、`logρ ≥ 0`。则
`πQ(1+v²)/(2α²) + negψ + logρ - (π/(2α)) v - 1/α ≥ πQ/2 - 3`，且 `πQ/2 - 3 > 0`。 -/
theorem mono_core (α Q v negψ logρ : ℝ) (hα1 : 3 / 5 ≤ α) (hα2 : α ≤ 1) (hQ : 2 ≤ Q)
    (hv : 0 ≤ v) (hψ : 0 < negψ) (hlog : 0 ≤ logρ) :
    π / 2 * Q - 3 ≤
      π * Q * (1 + v ^ 2) / (2 * α ^ 2) + negψ + logρ - π / (2 * α) * v - 1 / α ∧
    0 < π / 2 * Q - 3 := by
  have hα0 : 0 < α := by linarith
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi4 : π < 3.15 := Real.pi_lt_d2
  -- 令 β = 1/α ∈ [1, 5/3]
  set β : ℝ := 1 / α with hβ_def
  have hβ1 : 1 ≤ β := by
    rw [hβ_def, le_div_iff₀ hα0]; linarith
  have hβ2 : β ≤ 5 / 3 := by
    rw [hβ_def, div_le_iff₀ hα0]; linarith
  have e1 : π * Q * (1 + v ^ 2) / (2 * α ^ 2) = π / 2 * Q * (1 + v ^ 2) * β ^ 2 := by
    rw [hβ_def]; field_simp
  have e2 : π / (2 * α) * v = π / 2 * v * β := by
    rw [hβ_def]; field_simp
  rw [e1, e2]
  -- 第一项 ≥ πQ/2 (1+v²)，第二项 ≤ (π/2)(5/3) v
  have h1 : π / 2 * Q * (1 + v ^ 2) ≤ π / 2 * Q * (1 + v ^ 2) * β ^ 2 := by
    have : 1 ≤ β ^ 2 := by nlinarith
    have h0 : 0 ≤ π / 2 * Q * (1 + v ^ 2) := by positivity
    nlinarith
  have h2 : π / 2 * v * β ≤ π / 2 * v * (5 / 3) := by
    have : 0 ≤ π / 2 * v := by positivity
    nlinarith
  -- Q v² - (5/3) v ≥ -25/(36 Q) ≥ -25/72
  have h3 : -(25 / 72) ≤ Q * v ^ 2 - 5 / 3 * v := by
    have hQ0 : 0 < Q := by linarith
    have hsq : 0 ≤ Q * (v - 5 / (6 * Q)) ^ 2 := by positivity
    have hexp : Q * (v - 5 / (6 * Q)) ^ 2 = Q * v ^ 2 - 5 / 3 * v + 25 / (36 * Q) := by
      field_simp; ring
    have h25 : 25 / (36 * Q) ≤ 25 / 72 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h4 : π / 2 * (Q * v ^ 2 - 5 / 3 * v) ≥ -(π / 2 * (25 / 72)) := by
    have : 0 ≤ π / 2 := by positivity
    nlinarith
  constructor
  · nlinarith
  · nlinarith

end PaperVerify.MLZeros
