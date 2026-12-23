import Coelestis.ChemicalEngineering.InterfacialMassTransfer

/-!
# Tests for CE-09 · Interfacial mass transfer: film, penetration and surface-renewal theories

1. **Film, the hypotheses can hold together and a known answer**: a film of thickness `δ = 2` with
   `D = 3`, interfacial concentration `cᵢ = 5` and bulk `c_b = 1` and the linear profile
   `c(x) = 5 − 2x` satisfies every hypothesis of CE-09.1/CE-09.2; the flux is `(3/2) · 4 = 6` and
   the profile at mid-film is `3`.
2. **Penetration, known answers**: the interfacial value is `cᵢ`; with `D = π` and `tₑ = 1` the
   average coefficient is `2√(π/π) = 2`; with `D = π`, `t = 1`, `cᵢ = 3`, `c_b = 1` the
   instantaneous interfacial flux is `2`; the hypotheses `D > 0`, `t > 0` can hold.
3. **Surface renewal, known answers**: `√(D s)` with `D = s = 2` is `2`, and the age-averaged flux
   for `D = 4`, `s = 1`, `cᵢ = 1`, `c_b = 0` is `2`.
-/

namespace Coelestis.ChemicalEngineering.InterfacialMassTransferTest

open Coelestis.ChemicalEngineering Coelestis.DefectsDiffusion Set Real

private lemma deriv_affine (a b : ℝ) : deriv (fun y : ℝ => a + b * y) = fun _ => b := by
  funext y
  exact ((hasDerivAt_id y).const_mul b |>.const_add a).deriv.trans (by simp)

/-- The film profile `c(x) = 5 − 2x`. -/
private def filmTest (y : ℝ) : ℝ := 5 + (-2) * y

private lemma filmTest_steady : ∀ x ∈ Ioo (0 : ℝ) 2,
    deriv (intrinsicFlux (fun _ => (3 : ℝ)) filmTest) x = 0 := by
  intro x _
  have hJ : intrinsicFlux (fun _ => (3 : ℝ)) filmTest = fun _ => -3 * (-2) := by
    funext y
    rw [intrinsicFlux, show filmTest = fun y => 5 + (-2) * y from rfl, deriv_affine]
  rw [hJ]; simp

private lemma filmTest_contDiff : ContDiffOn ℝ 2 filmTest (Ioo 0 2) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn

private lemma filmTest_cont : ContinuousOn filmTest (Icc 0 2) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

/-- Test 1: the film hypotheses hold and the flux is `6`. -/
example : ∀ x ∈ Ioo (0 : ℝ) 2, intrinsicFlux (fun _ => (3 : ℝ)) filmTest x = 6 := by
  intro x hx
  rw [film_flux (by norm_num) (by norm_num) filmTest_cont filmTest_contDiff filmTest_steady
    (cᵢ := 5) (c_b := 1) (by norm_num [filmTest]) (by norm_num [filmTest]) x hx, filmCoefficient]
  norm_num

/-- Test 1b: the linear-profile theorem gives the mid-film value `3`. -/
example : filmTest 1 = 3 := by
  rw [film_profile_linear (D := 3) (by norm_num) (by norm_num) filmTest_cont filmTest_contDiff
    filmTest_steady (cᵢ := 5) (c_b := 1) (by norm_num [filmTest]) (by norm_num [filmTest]) 1 ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Test 2: the penetration hypotheses `D > 0`, `t > 0` can hold, and then the theorems apply. -/
example : ContDiff ℝ 2 (penetrationProfile 1 0 1 1) :=
  (penetration_diffusion_equation (cᵢ := 1) (c_b := 0) one_pos one_pos 0).1

/-- Test 2: the interfacial value is `cᵢ`. -/
example : penetrationProfile 7 2 3 5 0 = 7 := penetration_surface 7 2 3 5

/-- Test 2: with `D = π`, `t = 1`, `cᵢ = 3`, `c_b = 1` the interfacial flux is `2`. -/
example : intrinsicFlux (fun _ => π) (penetrationProfile 3 1 π 1) 0 = 2 := by
  rw [penetration_surface_flux pi_pos one_pos]
  rw [mul_one, div_self pi_pos.ne', Real.sqrt_one]; norm_num

/-- Test 2: with `D = π`, `tₑ = 1` the average penetration coefficient is `2`. -/
example : penetrationCoefficient π 1 = 2 := by
  rw [penetrationCoefficient, mul_one, div_self pi_pos.ne', Real.sqrt_one, mul_one]

/-- Test 3: `√(2 · 2) = 2`. -/
example : surfaceRenewalCoefficient 2 2 = 2 := by
  rw [surfaceRenewalCoefficient, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 3: the age-averaged flux for `D = 4`, `s = 1`, `cᵢ = 1`, `c_b = 0` is `2`. -/
example : ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-(1 * t)) *
    intrinsicFlux (fun _ => (4 : ℝ)) (penetrationProfile 1 0 4 t) 0 = 2 := by
  rw [surfaceRenewal_mean_flux (by norm_num) one_pos, surfaceRenewalCoefficient,
    show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Coelestis.ChemicalEngineering.InterfacialMassTransferTest
