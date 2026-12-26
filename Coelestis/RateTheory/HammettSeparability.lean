import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# RT-10 (extension draft) · Cross-series Hammett tables and parallel mechanisms

**Theory and setting.** `L i j = log₁₀(k_ij / k_i0)` for reaction series `i` and substituents `j`.
The
cross-series Hammett relation says `L i j = ρ i · σ j` with one substituent scale for all series.

**Results.**
* Such `ρ, σ` exist if and only if every `2 × 2` minor of `L` vanishes. This is a test on data that
  does not refer to a chosen `σ` scale. The factors are determined only up to a common rescaling.
* If a substrate reacts by two parallel channels with reaction constants `ρ₁, ρ₂` and equal parent
  rates, the logarithm of the total rate is an affine function of `σ` only when `ρ₁ = ρ₂`.

**Proof sketch.** If some entry `L i₀ j₀` is nonzero, take `σ j = L i₀ j` and `ρ i = L i j₀ / L i₀
j₀`.
For two channels, evaluating an affine function at `σ = −1, 0, 1` gives
`(u + v)(1/u + 1/v) = 4` with `u = 10^ρ₁`, `v = 10^ρ₂`, so `u = v`.

**Not covered.** Taft and Swain–Lupton scales beyond the rank statement, and measured data.

Catalogue id: RT-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

/-- A table of log rate ratios factorizes as `ρ i · σ j` exactly when its `2 × 2` minors vanish. -/
theorem hammett_table_separable_iff {ι κ : Type*} (L : ι → κ → ℝ) :
    (∃ (ρ : ι → ℝ) (σ : κ → ℝ), ∀ i j, L i j = ρ i * σ j) ↔
      ∀ i i' j j', L i j * L i' j' = L i j' * L i' j := by
  constructor
  · rintro ⟨ρ, σ, h⟩ i i' j j'
    rw [h i j, h i' j', h i j', h i' j]
    ring
  · intro hMinor
    by_cases hZero : ∀ i j, L i j = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun i j => by rw [hZero i j]; ring⟩
    · push_neg at hZero
      obtain ⟨i₀, j₀, h0⟩ := hZero
      refine ⟨fun i => L i j₀ / L i₀ j₀, fun j => L i₀ j, fun i j => ?_⟩
      have h := hMinor i i₀ j j₀
      field_simp
      linarith

/-- Two parallel channels obey an affine Hammett relation only if their reaction constants agree. -/
theorem hammett_parallel_channels_affine_iff (ρ₁ ρ₂ : ℝ) :
    (∃ ρ c : ℝ, ∀ σ : ℝ,
      Real.logb 10 ((10 : ℝ) ^ (ρ₁ * σ) + (10 : ℝ) ^ (ρ₂ * σ)) = ρ * σ + c) ↔ ρ₁ = ρ₂ := by
  have hTen : (0 : ℝ) < 10 := by norm_num
  constructor
  · rintro ⟨ρ, c, h⟩
    set u : ℝ := (10 : ℝ) ^ ρ₁ with hu
    set v : ℝ := (10 : ℝ) ^ ρ₂ with hv
    have hu0 : 0 < u := Real.rpow_pos_of_pos hTen _
    have hv0 : 0 < v := Real.rpow_pos_of_pos hTen _
    have hOne := h 1
    have hNeg := h (-1)
    have hMid := h 0
    have e1 : (10 : ℝ) ^ (ρ₁ * -1) = u⁻¹ := by
      rw [mul_neg_one, Real.rpow_neg hTen.le]
    have e2 : (10 : ℝ) ^ (ρ₂ * -1) = v⁻¹ := by
      rw [mul_neg_one, Real.rpow_neg hTen.le]
    rw [mul_one, mul_one, ← hu, ← hv] at hOne
    rw [e1, e2] at hNeg
    rw [mul_zero, mul_zero, Real.rpow_zero] at hMid
    have hs : 0 < u + v := by linarith
    have ht : 0 < u⁻¹ + v⁻¹ := add_pos (inv_pos.mpr hu0) (inv_pos.mpr hv0)
    have hLog : Real.logb 10 ((u + v) * (u⁻¹ + v⁻¹)) = Real.logb 10 (((1 : ℝ) + 1) * (1 + 1)) := by
      rw [Real.logb_mul hs.ne' ht.ne', Real.logb_mul (by norm_num) (by norm_num), hOne, hNeg, hMid]
      ring
    have hEq : (u + v) * (u⁻¹ + v⁻¹) = ((1 : ℝ) + 1) * (1 + 1) :=
      Real.logb_injOn_pos (by norm_num) (Set.mem_Ioi.mpr (mul_pos hs ht))
        (Set.mem_Ioi.mpr (by norm_num)) hLog
    have hSq : (u - v) ^ 2 = 0 := by
      have hClear : (u + v) * (u⁻¹ + v⁻¹) * (u * v) = (u + v) ^ 2 := by
        field_simp
        ring
      rw [hEq] at hClear
      nlinarith
    have hUV : u = v := by
      have h0 := pow_eq_zero_iff (two_ne_zero) |>.mp hSq
      linarith
    have hBack := congrArg (Real.logb 10) hUV
    rw [hu, hv, Real.logb_rpow hTen (by norm_num), Real.logb_rpow hTen (by norm_num)] at hBack
    exact hBack
  · rintro rfl
    refine ⟨ρ₁, Real.logb 10 2, fun σ => ?_⟩
    have hPow : (0 : ℝ) < (10 : ℝ) ^ (ρ₁ * σ) := Real.rpow_pos_of_pos hTen _
    rw [← two_mul, Real.logb_mul (by norm_num) hPow.ne', Real.logb_rpow hTen (by norm_num)]
    ring

end Coelestis.RateTheory
