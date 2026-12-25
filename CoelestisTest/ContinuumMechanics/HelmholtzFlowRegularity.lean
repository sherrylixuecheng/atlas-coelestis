import Coelestis.ContinuumMechanics.HelmholtzFlowRegularity
import CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow

/-!
# Tests for FL-07 · Joint regularity of the Lagrangian flow map

Plane shear `u(t, x) = (x₁, 0, 0)` (from the `HelmholtzEulerVorticity` tests), which is C² with
spatial gradient of norm at most `1`.

* Known answer: the jointly C² flow map produced by `lagrangian_flow_smooth`, and the jointly C¹
  one produced by `lagrangian_flow_contDiff_one`, are the explicit shear flow
  `X(t, a) = a + t (a₁, 0, 0)`.
* Non-vacuity: all hypotheses of the three theorems hold for the shear, and the conclusions give
  injectivity and a positive Jacobian for the shear flow at every time.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzFlowRegularity

open Coelestis.ContinuumMechanics CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
open CoelestisTest.ContinuumMechanics.HelmholtzLagrangianFlow
open scoped NNReal

/-- Known answer and non-vacuity of `lagrangian_flow_smooth`: the derived smooth flow of the
shear is the explicit shear flow, which is therefore injective at every time with positive
Jacobian. -/
theorem shear_smooth_flow :
    ContDiff ℝ 2 shearFlow ∧ (∀ t, Function.Injective fun a => shearFlow (t, a)) ∧
      ∀ t a, 0 < (materialDeformation shearFlow t a).det := by
  obtain ⟨X, h0, hp, hX2, -, hinj, hdet⟩ :=
    lagrangian_flow_smooth shearVelocity shearVelocity_contDiff 1 shear_grad_bound
  have hX : X = shearFlow := shear_derived_flow_eq X h0 hp
  subst hX
  exact ⟨hX2, hinj, hdet⟩

/-- Known answer for `lagrangian_flow_contDiff_one`: its flow map is the shear flow. -/
theorem shear_C1_flow :
    ∃ X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, X = shearFlow ∧ ContDiff ℝ 1 X := by
  obtain ⟨X, F, h0, hX1, -, hp, -⟩ :=
    lagrangian_flow_contDiff_one shearVelocity (shearVelocity.contDiff) 1 shear_grad_bound
  exact ⟨X, shear_derived_flow_eq X h0 hp, hX1⟩

/-- Non-vacuity of `lagrangian_flow_contDiff_two`: for the shear the derived spatial derivative
is jointly C¹. -/
theorem shear_C2_flow :
    ∃ F : ℝ → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)),
      (∀ t a, HasFDerivAt (fun b => shearFlow (t, b)) (F t a) a) ∧
      ContDiff ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) := by
  obtain ⟨X, F, h0, -, -, hp, hFX, hF1, -⟩ :=
    lagrangian_flow_contDiff_two shearVelocity shearVelocity_contDiff 1 shear_grad_bound
  have hX : X = shearFlow := shear_derived_flow_eq X h0 hp
  subst hX
  exact ⟨F, hFX, hF1⟩

end CoelestisTest.ContinuumMechanics.HelmholtzFlowRegularity
