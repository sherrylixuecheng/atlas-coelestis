import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlux
import CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow

/-!
# Tests for FL-07 · Helmholtz's second theorem with the Lagrangian flow derived

Plane shear `u(t, x) = (x₁, 0, 0)` with zero acceleration potential (from the
`HelmholtzEulerVorticity` tests), whose vorticity is the constant `(0, 0, −1)`.

* Known answer: for the derived flow of the shear, the vorticity flux density through the
  transported horizontal plane `S(p, q) = (p, q, 0)` is `−1` at every time and label.
* Non-vacuity: the headline `helmholtz_vorticity_flux_of_lipschitz_velocity` applies to the shear
  and yields a flow map with positive Jacobian for which flux constancy holds.
* Non-vacuity of the chart-change hypotheses: the identity change of labels on the unit square.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlux

open Coelestis.ContinuumMechanics Coelestis.Plasma MeasureTheory
open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
open CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow
open scoped NNReal

/-- The horizontal plane `(p, q) ↦ (p, q, 0)`. -/
noncomputable def planePatch : ℝ × ℝ →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 0 1 : Fin 3 → ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 1 1 : Fin 3 → ℝ)

/-- Known answer: the flux density of the shear vorticity through the transported plane, for the
derived flow map, is `−1` at every time. -/
theorem shear_plane_flux_density :
    ∃ X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ a, X (0, a) = a) ∧
      ∀ t z, (materialFluxFrame (eulerVorticity shearVelocity (t, X (t, planePatch z)))
        (fderiv ℝ (fun w => X (t, planePatch w)) z (1, 0))
        (fderiv ℝ (fun w => X (t, planePatch w)) z (0, 1))).det = -1 := by
  obtain ⟨X, F, h0, hp, hF0, hFX, hFode, -⟩ :=
    lagrangian_flow_of_lipschitz_velocity shearVelocity (shearVelocity.contDiff) 1
      shear_grad_bound
  refine ⟨X, h0, fun t z => ?_⟩
  rw [lagrangian_flux_density_eq_initial shearVelocity (fun _ => 0) shearVelocity_contDiff
    contDiff_const shear_euler X F h0 hp hF0 hFX hFode planePatch planePatch.differentiable t z,
    shear_vorticity, planePatch.fderiv]
  simp [planePatch, Matrix.det_fin_three, materialFluxFrame]

/-- Non-vacuity of the headline for the shear: the derived flow has positive Jacobian and the
flux through the transported plane over any measure is the same at times `0` and `1`. -/
theorem shear_flux_headline (m : Measure (ℝ × ℝ)) :
    ∃ X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, ∃ F : ℝ → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)),
      (∀ t a, 0 < (F t a).det) ∧
      (∫ z, (materialFluxFrame (eulerVorticity shearVelocity (1, X (1, planePatch z)))
        (fderiv ℝ (fun w => X (1, planePatch w)) z (1, 0))
        (fderiv ℝ (fun w => X (1, planePatch w)) z (0, 1))).det ∂m) =
      ∫ z, (materialFluxFrame (eulerVorticity shearVelocity (0, X (0, planePatch z)))
        (fderiv ℝ (fun w => X (0, planePatch w)) z (1, 0))
        (fderiv ℝ (fun w => X (0, planePatch w)) z (0, 1))).det ∂m := by
  obtain ⟨X, F, -, -, -, hpos, hflux⟩ :=
    helmholtz_vorticity_flux_of_lipschitz_velocity shearVelocity (fun _ => 0)
      shearVelocity_contDiff contDiff_const shear_euler 1 shear_grad_bound
  exact ⟨X, F, hpos, hflux planePatch planePatch.differentiable m 0 1⟩

/-- Non-vacuity of the chart-change hypotheses: the identity change of labels on the unit
square is injective with positive Jacobian, so the chart identity applies to the plane. -/
theorem plane_chart_identity :
    (∫ z in id '' Set.Icc (0 : ℝ × ℝ) 1, (materialFluxFrame ![0, 0, -1]
      (fderiv ℝ planePatch z (1, 0)) (fderiv ℝ planePatch z (0, 1))).det) =
    ∫ y in Set.Icc (0 : ℝ × ℝ) 1, (materialFluxFrame ![0, 0, -1]
      (fderiv ℝ (fun w => planePatch (id w)) y (1, 0))
      (fderiv ℝ (fun w => planePatch (id w)) y (0, 1))).det :=
  material_flux_chart_change (fun _ => ![0, 0, -1]) planePatch planePatch.differentiable id
    (fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ)) _ measurableSet_Icc
    (fun y _ => hasFDerivAt_id y) (Set.injOn_id _)
    (fun _ _ => by simp [ContinuousLinearMap.det])

end CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlux
