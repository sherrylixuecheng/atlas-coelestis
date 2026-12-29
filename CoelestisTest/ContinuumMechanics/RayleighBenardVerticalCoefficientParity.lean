import Coelestis.ContinuumMechanics.RayleighBenardVerticalCoefficientParity

/-! # FL-20 · The first sine mode and even constant mode -/

set_option autoImplicit false
open scoped lp ENNReal
open Coelestis.ContinuumMechanics

namespace CoelestisTest.ContinuumMechanics

example : ∃ g : ℓ²(ℤ, ℂ), ‖g‖ = 1 ∧ g 0 = 0 ∧
    g 1 = -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∧
    g (-1) = Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨E, hE, _⟩ := rayleigh_vertical_sine_coefficient_isometry
  let f : ℓ²(ℕ, ℂ) := lp.single 2 0 1
  obtain ⟨h0, h⟩ := hE f
  have hPos := (h 0).1
  have hNeg := (h 0).2
  refine ⟨E f, ?_, h0, ?_, ?_⟩
  · change ‖E (lp.single 2 0 (1 : ℂ))‖ = 1
    rw [E.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    simp
  · simpa [f, lp.coeFn_single] using hPos
  · simpa [f, lp.coeFn_single] using hNeg

example : ∃ g : ℓ²(ℤ, ℂ), ‖g‖ = 1 ∧ g 0 = 1 ∧ g 1 = 0 ∧ g (-1) = 0 := by
  obtain ⟨E, hE, _⟩ := rayleigh_vertical_cosine_coefficient_isometry
  let f : ℓ²(ℕ, ℂ) := lp.single 2 0 1
  obtain ⟨h0, h⟩ := hE f
  refine ⟨E f, ?_, ?_, ?_, ?_⟩
  · change ‖E (lp.single 2 0 (1 : ℂ))‖ = 1
    rw [E.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    simp
  · simpa [f, lp.coeFn_single] using h0
  · simpa [f, lp.coeFn_single] using (h 0).1
  · simpa [f, lp.coeFn_single] using (h 0).2

end CoelestisTest.ContinuumMechanics
