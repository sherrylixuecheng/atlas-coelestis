import Coelestis.Electrochemistry.LevichBoundaryLayer

/-! # Levich boundary-layer checks
The zero-advection profile is affine. For positive advection a uniform
concentration has zero flux and satisfies the prescribed far-field limit. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real Filter MeasureTheory Set
open scoped Topology

example :
    (fun z : ℝ ↦ 3 * z) 2 = (fun z : ℝ ↦ 3 * z) 0 +
      (fun _ : ℝ ↦ (3 : ℝ)) 0 * ∫ t in (0 : ℝ)..2, exp (-(0 : ℝ) * t ^ 3) := by
  exact (levich_profile_from_equation 0 (C := fun z ↦ 3 * z) (G := fun _ ↦ 3)
    (fun z _ ↦ by simpa using (hasDerivAt_id z).const_mul (3 : ℝ))
    (fun z _ ↦ by simpa using hasDerivAt_const z (3 : ℝ)) 2 (by norm_num)).2

example : (0 : ℝ) = (2 - 2) / (∫ t in Ioi (0 : ℝ), exp (-1 * t ^ 3)) := by
  exact levich_wall_gradient (b := 1) (Cbulk := 2) (C := fun _ ↦ 2) (G := fun _ ↦ 0)
    (by norm_num) (fun z _ ↦ hasDerivAt_const z (2 : ℝ))
    (fun z _ ↦ by simpa using hasDerivAt_const z (0 : ℝ)) tendsto_const_nhds

/-! With convection `b = 1`, the Levich profile `G z = exp(-z³)`,
`C z = 1 + ∫₀ᶻ exp(-t³)` has a nonzero wall gradient `G 0 = 1` and bulk value
`1 + ∫₀^∞ exp(-t³)`. -/

private noncomputable def levG (z : ℝ) : ℝ := exp (-1 * z ^ 3)
private noncomputable def levC (z : ℝ) : ℝ := 1 + ∫ t in (0 : ℝ)..z, exp (-1 * t ^ 3)

private lemma levC_deriv (z : ℝ) : HasDerivAt levC (levG z) z := by
  have hc : Continuous (fun t : ℝ ↦ exp (-1 * t ^ 3)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).const_add 1

private lemma levG_deriv (z : ℝ) : HasDerivAt levG (-(3 * 1) * z ^ 2 * levG z) z := by
  show HasDerivAt (fun x => exp (-1 * x ^ 3)) _ z
  have h := ((hasDerivAt_pow 3 z).const_mul (-1 : ℝ)).exp
  convert h using 1
  show -(3 * 1) * z ^ 2 * exp (-1 * z ^ 3) = _
  norm_num <;> ring

/-- The profile theorem with nonzero convection reproduces the integral representation. -/
example (z : ℝ) (hz : 0 ≤ z) :
    levG z = levG 0 * exp (-1 * z ^ 3) ∧
      levC z = levC 0 + levG 0 * ∫ t in (0 : ℝ)..z, exp (-1 * t ^ 3) :=
  levich_profile_from_equation 1 (fun z _ ↦ levC_deriv z) (fun z _ ↦ levG_deriv z) z hz

/-- Non-vacuity of the wall-gradient theorem with a nonzero gradient `G 0 = 1`. -/
example : levG 0 = 1 ∧
    levG 0 = ((1 + ∫ t in Ioi (0 : ℝ), exp (-1 * t ^ 3)) - levC 0) /
      (∫ t in Ioi (0 : ℝ), exp (-1 * t ^ 3)) := by
  refine ⟨by simp [levG], ?_⟩
  have hInt : IntegrableOn (fun t : ℝ ↦ exp (-1 * t ^ 3)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
    apply h.congr_fun _ measurableSet_Ioi
    intro t _
    simp
  exact levich_wall_gradient (b := 1) (by norm_num) (fun z _ ↦ levC_deriv z)
    (fun z _ ↦ levG_deriv z)
    ((intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id).const_add 1)

end CoelestisTest.Electrochemistry
