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

Catalogue id: RT-10. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

/-- A table of log rate ratios factorizes as `ρ i · σ j` exactly when its `2 × 2` minors vanish. -/
theorem hammett_table_separable_iff {ι κ : Type*} (L : ι → κ → ℝ) :
    (∃ (ρ : ι → ℝ) (σ : κ → ℝ), ∀ i j, L i j = ρ i * σ j) ↔
      ∀ i i' j j', L i j * L i' j' = L i j' * L i' j := by
  constructor
  · rintro ⟨ρ, σ, hL⟩ i i' j j'
    simp only [hL]
    ring
  · intro hMinors
    by_cases hNonzero : ∃ i j, L i j ≠ 0
    · obtain ⟨i₀, j₀, hPivot⟩ := hNonzero
      refine ⟨fun i => L i j₀ / L i₀ j₀, L i₀, fun i j => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hPivot]
      exact hMinors i i₀ j j₀
    · refine ⟨fun _ => 0, fun _ => 0, fun i j => ?_⟩
      simpa using not_ne_iff.mp (show ¬ L i j ≠ 0 from fun h => hNonzero ⟨i, j, h⟩)

/-- Two parallel channels obey an affine Hammett relation only if their reaction constants agree. -/
theorem hammett_parallel_channels_affine_iff (ρ₁ ρ₂ : ℝ) :
    (∃ ρ c : ℝ, ∀ σ : ℝ,
      Real.logb 10 ((10 : ℝ) ^ (ρ₁ * σ) + (10 : ℝ) ^ (ρ₂ * σ)) = ρ * σ + c) ↔ ρ₁ = ρ₂ := by
  have hBase : (0 : ℝ) < 10 := by norm_num
  have hBaseNe : (10 : ℝ) ≠ 1 := by norm_num
  constructor
  · rintro ⟨ρ, c, hLine⟩
    let u := (10 : ℝ) ^ ρ₁
    let v := (10 : ℝ) ^ ρ₂
    have hu : 0 < u := Real.rpow_pos_of_pos hBase _
    have hv : 0 < v := Real.rpow_pos_of_pos hBase _
    have hZero : Real.logb 10 2 = c := by
      have h := hLine 0
      norm_num at h
      exact h
    have hPlus : Real.logb 10 (u + v) = ρ + c := by simpa [u, v] using hLine 1
    have hMinus : Real.logb 10 (u⁻¹ + v⁻¹) = -ρ + c := by
      simpa [u, v, Real.rpow_neg hBase.le] using hLine (-1)
    have hLogs : Real.logb 10 ((u + v) * (u⁻¹ + v⁻¹)) = Real.logb 10 (2 * 2) := by
      rw [Real.logb_mul (by positivity : u + v ≠ 0) (by positivity : u⁻¹ + v⁻¹ ≠ 0),
        Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith only [hZero, hPlus, hMinus]
    have hProduct : (u + v) * (u⁻¹ + v⁻¹) = 2 * 2 :=
      Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 10)
        (show 0 < (u + v) * (u⁻¹ + v⁻¹) by positivity) (by norm_num) hLogs
    field_simp [hu.ne', hv.ne'] at hProduct
    have hEqual : u = v := by
      have hSquare : (u - v) ^ 2 = 0 := by nlinarith only [hProduct]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSquare)
    simpa [u, v, Real.logb_rpow hBase hBaseNe] using congrArg (Real.logb 10) hEqual
  · rintro rfl
    refine ⟨ρ₁, Real.logb 10 2, fun σ => ?_⟩
    rw [← two_mul, Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos hBase _).ne', Real.logb_rpow hBase hBaseNe, add_comm]

end Coelestis.RateTheory
