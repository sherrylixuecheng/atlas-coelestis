import Coelestis.Electromagnetism.FabryPerot

/-!
# Tests for EL-23 · Fabry–Pérot transmission and the Airy function

1. **The hypotheses can hold together** (the statements are not vacuous):
   - mirrors with `R = 1/4`, internal amplitude `ρ = 1/2` and transmission product `τ = 3/4`
     satisfy `|ρ|² = R`, `|τ|² = (1 − R)²` and `‖ρ‖ < 1`;
   - `R = 1/2` has `0 < R < 1` and coefficient of finesse `F = 8 ≥ 1`, so the half-width theorems
     apply;
   - air (`n₁ = 1`) and glass (`n₂ = 3/2`) at normal incidence satisfy the slab hypotheses.
2. **Known answers**:
   - on resonance (`δ = 0`) the partial waves `3/4 · (1/4)ⁿ` sum to the amplitude `1` (full
     transmission), and the Airy theorem gives `T = 1`;
   - `F = 8` for `R = 1/2`, and the high-reflectance finesse formula gives `π √(1/2)/(1/2) = π √2`;
   - the minimum transmittance for `R = 1/2` is `(1/2)²/(3/2)² = 1/9 = 1/(1 + F)`;
   - glass at normal incidence: `r_s' = 1/5`, `t_s t_s' = 24/25 = 1 − r_s²`, and the slab
     transmittance at `δ = π` is `(24/25)²/(26/25)² = 144/169`.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism
open Stoodfast.Fields.Optics.Interference (airy)

/-- Test 1a: the lossless-mirror hypotheses hold for `R = 1/4`, `ρ = 1/2`, `τ = 3/4`. -/
example : Complex.normSq (1 / 2 : ℂ) = 1 / 4 ∧
    Complex.normSq (3 / 4 : ℂ) = (1 - 1 / 4 : ℝ) ^ 2 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 4 : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]; norm_num
  · rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]; norm_num
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num

/-- Test 1b: `R = 1/2` satisfies the half-width hypotheses, with `F = 8`. -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ coefficientOfFinesse (1 / 2) = 8 ∧
    1 ≤ coefficientOfFinesse (1 / 2) := by
  simp only [coefficientOfFinesse]; norm_num

/-- Test 1c: the slab hypotheses hold for air and glass at normal incidence. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧ 0 < Real.cos 0 := by
  simp only [Real.cos_zero]; norm_num

/-- Test 2a: on resonance the partial waves `3/4 · (1/4)ⁿ` sum to `1`. -/
example : HasSum (etalonPartialWave (3 / 4) (1 / 2) 0) 1 := by
  have h := hasSum_etalonPartialWave (3 / 4) (ρ := 1 / 2)
    (by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num) 0
  have hA : etalonAmplitude (3 / 4) (1 / 2) 0 = 1 := by
    simp only [etalonAmplitude, roundTrip, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    norm_num
  rwa [hA] at h

/-- Test 2b: on resonance the Airy function gives full transmission. -/
example : airy (1 / 4) 0 = 1 := by
  have := (airy_eq_one_iff (R := 1 / 4) (by norm_num) (by norm_num) 0).mpr ⟨0, by simp⟩
  exact this

/-- Test 2c: the high-reflectance finesse formula at `R = 1/2` gives `π √2`. -/
example : finesse (1 / 2) = Real.pi * Real.sqrt 2 := by
  rw [finesse_eq (by norm_num) (by norm_num)]
  have h : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]; ring

/-- Test 2d: the minimum transmittance for `R = 1/2` is `1/9`. -/
example : IsLeast (Set.range (airy (1 / 2))) (1 / 9) := by
  have := airy_isLeast (R := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- Test 2e: Stokes relations for glass at normal incidence: `r_s' = 1/5`, `t_s t_s' = 24/25`. -/
example : fresnelRs (3 / 2) 1 0 0 = 1 / 5 ∧
    fresnelTs 1 (3 / 2) 0 0 * fresnelTs (3 / 2) 1 0 0 = 24 / 25 := by
  simp only [fresnelRs, fresnelTs, Real.cos_zero]; norm_num

/-- Test 2f: a glass slab at normal incidence and anti-resonance transmits `144/169`. -/
example : Complex.normSq (etalonAmplitude
      ((fresnelTs 1 (3 / 2) 0 0 * fresnelTs (3 / 2) 1 0 0 : ℝ) : ℂ) (fresnelRs (3 / 2) 1 0 0 : ℂ)
      Real.pi) = 144 / 169 := by
  rw [slab_transmittance_s one_pos (by norm_num) (by simp) (by simp) Real.pi]
  have hr : fresnelRs 1 (3 / 2) 0 0 = -1 / 5 := by
    simp only [fresnelRs, Real.cos_zero]; norm_num
  rw [hr, airy_eq_coefficientOfFinesse, show Real.pi / 2 = Real.pi / 2 from rfl, Real.sin_pi_div_two]
  simp only [coefficientOfFinesse]
  norm_num

end Coelestis.Electromagnetism.Test
