import Coelestis.ContinuumMechanics.HelmholtzSmoothFlowCorollaries
import CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlux

/-!
# Tests for FL-07 · Helmholtz theorems and Reynolds transport with the C² flow map derived

Plane shear `u(t, x) = (x₁, 0, 0)` with zero acceleration potential.

* Known answer: the flow map asserted by each corollary is the explicit shear flow (uniqueness
  of the flow).
* Non-vacuity: the chart-independent flux corollary applies to the horizontal plane with the
  identity change of labels on the unit square; the Kelvin + Stokes corollary applies to the
  flat unit disk; the Reynolds corollary applies to the shear.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzSmoothFlowCorollaries

open Coelestis.ContinuumMechanics Coelestis.Plasma MeasureTheory Real
open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
open CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow
open CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlux

/-- The chart-independent flux corollary for the shear: its flow map is the shear flow, and the
flux through the transported plane over the unit square is the same at times `0` and `1`. -/
theorem shear_chart_flux :
    (∫ y in Set.Icc (0 : ℝ × ℝ) 1, (materialFluxFrame
      (eulerVorticity shearVelocity (1, shearFlow (1, planePatch (id y))))
      (fderiv ℝ (fun w => shearFlow (1, planePatch (id w))) y (1, 0))
      (fderiv ℝ (fun w => shearFlow (1, planePatch (id w))) y (0, 1))).det) =
    ∫ z in id '' Set.Icc (0 : ℝ × ℝ) 1, (materialFluxFrame
      (eulerVorticity shearVelocity (0, shearFlow (0, planePatch z)))
      (fderiv ℝ (fun w => shearFlow (0, planePatch w)) z (1, 0))
      (fderiv ℝ (fun w => shearFlow (0, planePatch w)) z (0, 1))).det := by
  obtain ⟨X, h0, hp, hflux⟩ :=
    helmholtz_vorticity_flux_chart_independent_of_lipschitz_velocity shearVelocity (fun _ => 0)
      shearVelocity_contDiff contDiff_const shear_euler 1 shear_grad_bound
  have hX : X = shearFlow := shear_derived_flow_eq X h0 hp
  subst hX
  exact hflux planePatch planePatch.differentiable id
    (fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ)) _ measurableSet_Icc
    (fun y _ => hasFDerivAt_id y) (Set.injOn_id _)
    (fun _ _ => by simp [ContinuousLinearMap.det]) 0 1

/-- The Kelvin + Stokes corollary for the shear and the flat unit disk. -/
theorem shear_disk_flux (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (t, shearFlow (t, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (s, shearFlow (s, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (0, 1))).det := by
  obtain ⟨X, h0, hp, hflux⟩ :=
    helmholtz_disk_flux_of_lipschitz_velocity shearVelocity (fun _ => 0)
      shearVelocity_contDiff (differentiable_const 0) shear_euler 1 shear_grad_bound
  have hX : X = shearFlow := shear_derived_flow_eq X h0 hp
  subst hX
  exact hflux planePatch planePatch.contDiff s t

/-- Known answer for the Reynolds corollary: its flow map for the shear is the shear flow. -/
theorem shear_reynolds_flow :
    ∃ X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, X = shearFlow ∧ ∀ a, X (0, a) = a := by
  obtain ⟨X, h0, hp, -⟩ :=
    reynolds_transport_of_lipschitz_velocity shearVelocity shearVelocity_contDiff 1
      shear_grad_bound
  exact ⟨X, shear_derived_flow_eq X h0 hp, h0⟩

end CoelestisTest.ContinuumMechanics.HelmholtzSmoothFlowCorollaries
