import Coelestis.Spectroscopy.StricklerBerg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tests for SP-09 · Strickler–Berg relation

1. **The hypotheses can hold together** (the statement is not vacuous): in units
   `h = c = n = N_A = V = 1`, with `g_l = g_u = 1`, `B_lu = B_ul = 1`, `κ = 1` and the normalized
   Franck–Condon densities `a(ν̃) = f(ν̃) = e^{−ν̃}`, the spectra
   `σ(ν̃) = ν̃ e^{−ν̃}`, `ε(ν̃) = ν̃ e^{−ν̃} / ln 10`, `A(ν̃) = F(ν̃) = 8π ν̃³ e^{−ν̃}` satisfy every
   hypothesis of `strickler_berg`, which then applies.
2. **Known answer**: for the fluorescence spectrum `F(ν̃) = ν̃³ e^{−ν̃}`,
   `⟨ν̃⁻³⟩⁻¹ = ∫ ν̃³ e^{−ν̃} / ∫ e^{−ν̃} = Γ(4) / 1 = 6`.
3. **Known answer**: in the witness, the radiative rate is
   `k_r = ∫ 8π ν̃³ e^{−ν̃} dν̃ = 48π`, and `stricklerBergConstant 1 1 1 = 8π ln 10`.
-/

namespace Coelestis.Spectroscopy.Test

open Coelestis.Spectroscopy MeasureTheory

/-- `∫₀^∞ ν³ e^{−ν} dν = Γ(4) = 6`. -/
private theorem integral_cube_mul_exp_neg : ∫ ν in Set.Ioi (0 : ℝ), ν ^ 3 * Real.exp (-ν) = 6 := by
  have hΓ := Real.Gamma_eq_integral (s := 4) (by norm_num)
  have h4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [h4] at hΓ
  rw [hΓ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ν hν => ?_)
  have hν0 : (0 : ℝ) < ν := hν
  rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  ring

/-- Test 2: `⟨ν̃⁻³⟩⁻¹ = 6` for `F(ν̃) = ν̃³ e^{−ν̃}`. -/
example : invCubeMeanInv (fun ν => ν ^ 3 * Real.exp (-ν)) = 6 := by
  rw [invCubeMeanInv, integral_cube_mul_exp_neg]
  have e : ∫ ν in Set.Ioi (0 : ℝ), ν ^ 3 * Real.exp (-ν) / ν ^ 3 =
      ∫ ν in Set.Ioi (0 : ℝ), Real.exp (-ν) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun ν hν => ?_)
    have hν0 : (0 : ℝ) < ν := hν
    field_simp
  rw [e, integral_exp_neg_Ioi_zero]; norm_num

/-- Test 1: every hypothesis of `strickler_berg` holds for the witness spectra. -/
private theorem witness :
    ∫ ν in Set.Ioi (0 : ℝ), (fun ν : ℝ => 8 * Real.pi * ν ^ 3 * Real.exp (-ν)) ν =
      stricklerBergConstant 1 1 1 * 1 ^ 2 * (1 / 1) *
        invCubeMeanInv (fun ν : ℝ => 8 * Real.pi * ν ^ 3 * Real.exp (-ν)) *
        ∫ ν in Set.Ioi (0 : ℝ), (fun ν : ℝ => ν * Real.exp (-ν) / Real.log 10) ν / ν :=
  strickler_berg (h := 1) (c := 1) (n := 1) (NA := 1) (V := 1) (gl := 1) (gu := 1)
    (Blu := 1) (Bul := 1) (κ := 1) (a := fun ν => Real.exp (-ν)) (f := fun ν => Real.exp (-ν))
    (σ := fun ν => ν * Real.exp (-ν))
    one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos
    integral_exp_neg_Ioi_zero integral_exp_neg_Ioi_zero
    (fun ν _ => by ring)
    (fun ν _ => by
      have hl : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp)
    (by ring)
    (fun ν _ => by ring)
    (fun ν _ => by ring)

/-- Test 3: the radiative rate of the witness is `48π`. -/
example : ∫ ν in Set.Ioi (0 : ℝ), 8 * Real.pi * ν ^ 3 * Real.exp (-ν) = 48 * Real.pi := by
  have e : ∫ ν in Set.Ioi (0 : ℝ), 8 * Real.pi * ν ^ 3 * Real.exp (-ν) =
      ∫ ν in Set.Ioi (0 : ℝ), (8 * Real.pi) * (ν ^ 3 * Real.exp (-ν)) := by
    congr 1; ext ν; ring
  rw [e, integral_const_mul, integral_cube_mul_exp_neg]; ring

/-- Test 3: the prefactor in units `c = N_A = V = 1`. -/
example : stricklerBergConstant 1 1 1 = 8 * Real.pi * Real.log 10 := by
  simp [stricklerBergConstant]

end Coelestis.Spectroscopy.Test
