import Coelestis.GeneralRelativity.SphericalMetricCurvature

/-!
# Tests for the scalar curvature of the spherical areal metric

Known answers from the Christoffel computation: the Schwarzschild spatial slice is scalar-flat,
and the unit round three-sphere `dr²/(1 - r²) + r² dΩ²` has scalar curvature `6`. The flat profile
realizes every hypothesis of the metric version of GR-44.2 together.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity GravityInLean Filter Set

/-- Known answer: the Schwarzschild slice `dr²/(1 - 2m/r) + r² dΩ²` is scalar-flat outside
`r = 2m`, computed from the metric. -/
example (m : ℝ) (x : Coords 3) (hr : 2 * m < x 0) (hPos : 0 < x 0)
    (hs : Real.sin (x 1) ≠ 0) :
    arealMetricScalarCurvature (fun s => (1 - 2 * m / s)⁻¹) x = 0 := by
  have hf : 1 - 2 * m / x 0 ≠ 0 := by
    have : 2 * m / x 0 < 1 := (div_lt_one hPos).mpr hr
    linarith
  have hDeriv : HasDerivAt (fun s => 1 - 2 * m / s) (2 * m / x 0 ^ 2) (x 0) := by
    have h := ((hasDerivAt_id (x 0)).inv hPos.ne').const_mul (2 * m) |>.const_sub 1
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · simp; ring
  rw [arealMetricScalarCurvature_inv_eq (f' := fun s => 2 * m / s ^ 2) hPos.ne' hs hf hDeriv]
  unfold arealScalarCurvature
  field_simp
  ring

/-- Known answer: the unit round three-sphere has scalar curvature `6`. -/
example (x : Coords 3) (hPos : 0 < x 0) (hOne : x 0 < 1) (hs : Real.sin (x 1) ≠ 0) :
    arealMetricScalarCurvature (fun s => (1 - s ^ 2)⁻¹) x = 6 := by
  have hf : 1 - x 0 ^ 2 ≠ 0 := by nlinarith
  have hDeriv : HasDerivAt (fun s => 1 - s ^ 2) (-(2 * x 0)) (x 0) := by
    simpa using ((hasDerivAt_pow 2 (x 0)).const_sub 1)
  rw [arealMetricScalarCurvature_inv_eq (f' := fun s => -(2 * s)) hPos.ne' hs hf hDeriv]
  unfold arealScalarCurvature
  field_simp
  ring

private theorem flat_mass : arealHawkingMass (fun _ => 1) = fun _ => 0 := by
  funext r
  simp [arealHawkingMass]

/-- The flat profile satisfies the centre, nondegeneracy, metric-curvature and mass-limit
hypotheses together; the theorem returns zero mass and the rigidity clause. -/
example : 0 ≤ (0 : ℝ) ∧
    (∀ r ≥ 0, 0 ≤ arealHawkingMass (fun _ => 1) r ∧ arealHawkingMass (fun _ => 1) r ≤ 0) ∧
    ((0 : ℝ) = 0 ↔ ∀ r > 0, (fun _ : ℝ => (1 : ℝ)) r = 1) :=
  arealHawkingMass_bounds_and_rigidity_of_metric (f' := fun _ => 0) continuousWithinAt_const
    (fun r _ => hasDerivAt_const r 1) (fun _ _ => one_ne_zero)
    (fun x hx hs => by
      rw [arealMetricScalarCurvature_inv_eq (f := fun _ => (1 : ℝ)) (f' := fun _ => 0) hx.ne' hs
        one_ne_zero (hasDerivAt_const _ (1 : ℝ))]
      simp [arealScalarCurvature])
    (by rw [flat_mass]; exact tendsto_const_nhds)

end CoelestisTest.GeneralRelativity
