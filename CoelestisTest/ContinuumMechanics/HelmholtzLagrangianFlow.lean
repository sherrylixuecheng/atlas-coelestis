import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlow
import CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# Tests for FL-07 · Lagrangian flow map of a C¹ velocity field

The plane shear `u(t, x) = (x₁, 0, 0)` (from the `HelmholtzEulerVorticity` tests) has spatial
gradient of norm at most `1`. Known answer: every flow map of the shear, in particular the one
produced by `lagrangian_flow_of_lipschitz_velocity`, is the explicit map
`X(t, a) = a + t (a₁, 0, 0)`. Non-vacuity: the headline
`helmholtz_vortex_lines_of_lipschitz_velocity` applies to the shear with zero acceleration
potential, and gives Cauchy's formula for the constant vorticity `(0, 0, −1)` along the explicit
flow map.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow

open Coelestis.ContinuumMechanics CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
open scoped NNReal

lemma shear_partial (t : ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y => shearVelocity (t, y)) x = shear := by
  have h : HasFDerivAt (fun y => shearVelocity (t, y)) shear x := by
    have := shear.hasFDerivAt (x := x)
    simpa [shearVelocity] using this
  exact h.fderiv

lemma shear_norm_le : ‖shear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [shear_apply, one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  fin_cases i
  · simpa using norm_le_pi_norm x 1
  · simp
  · simp

lemma shear_grad_bound (t : ℝ) (x : Fin 3 → ℝ) :
    ‖fderiv ℝ (fun y => shearVelocity (t, y)) x‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  rw [shear_partial, NNReal.coe_one]
  exact shear_norm_le

lemma shear_shear (a : Fin 3 → ℝ) : shear (shear a) = 0 := by
  rw [shear_apply, shear_apply]
  funext i
  fin_cases i <;> rfl

lemma shearFlow_path (t : ℝ) (a : Fin 3 → ℝ) :
    HasDerivAt (fun s => shearFlow (s, a)) (shearVelocity (t, shearFlow (t, a))) t := by
  have h := ((hasDerivAt_id t).smul_const (shear a)).const_add a
  refine h.congr_deriv ?_
  show (1 : ℝ) • shear a = shear (shearFlow (t, a))
  simp only [shearFlow, map_add, map_smul, one_smul, shear_shear, smul_zero, add_zero]

/-- Known answer: any flow map of the shear velocity is the explicit shear flow; this uses the
existence and uniqueness clauses of `lagrangian_flow_of_lipschitz_velocity`. -/
theorem shear_derived_flow_eq (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (hX0 : ∀ a, X (0, a) = a)
    (hX : ∀ t a, HasDerivAt (fun s => X (s, a)) (shearVelocity (t, X (t, a))) t) :
    X = shearFlow := by
  obtain ⟨Y, F, -, -, -, -, -, huniq⟩ :=
    lagrangian_flow_of_lipschitz_velocity shearVelocity (shearVelocity.contDiff) 1
      shear_grad_bound
  rw [huniq X hX0 hX, huniq shearFlow (fun a => by simp [shearFlow]) shearFlow_path]

/-- Non-vacuity of the headline: for the shear with zero acceleration potential, the derived
spatial derivative of the explicit shear flow satisfies Cauchy's formula for the vorticity
`(0, 0, −1)`. -/
theorem shear_cauchy :
    ∃ F : ℝ → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)),
      (∀ t a, HasFDerivAt (fun b => shearFlow (t, b)) (F t a) a) ∧
      ∀ t a, (F t a).det • (![0, 0, -1] : Fin 3 → ℝ) = F t a ![0, 0, -1] := by
  obtain ⟨X, F, h0, hp, hFX, hC, -⟩ :=
    helmholtz_vortex_lines_of_lipschitz_velocity shearVelocity (fun _ => 0)
      shearVelocity_contDiff contDiff_const shear_euler 1 shear_grad_bound
  have hX : X = shearFlow := shear_derived_flow_eq X h0 hp
  subst hX
  refine ⟨F, hFX, fun t a => ?_⟩
  have h := hC t a
  rwa [shear_vorticity, shear_vorticity] at h

end CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow
