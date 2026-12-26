import Coelestis.ContinuumMechanics.HelmholtzMaterialVorticityEuler
import CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# Tests for FL-37 · Material vorticity transport from the incompressible Euler equations

* Non-vacuity and known answer: the plane shear `u = (x₁, 0, 0)` of the FL-07 tests is an
  incompressible steady Euler flow with zero acceleration potential and flow map
  `X(t, a) = a + t (a₁, 0, 0)`. At `t = 0` the deformation gradient is the identity, so `B = id`
  satisfies the left-inverse hypothesis, and the theorem returns the shear vorticity
  `(0, 0, −1)`.
* Non-vacuity of the zero-vorticity corollary: the fluid at rest with the identity flow map.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzMaterialVorticityEuler

open Coelestis.ContinuumMechanics Coelestis.Plasma
open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity

/-- The shear velocity is divergence free. -/
lemma shear_incompressible (t : ℝ) (x : Fin 3 → ℝ) :
    (patchDeformationMatrix (fderiv ℝ (fun y => shearVelocity (t, y)) x)).trace = 0 := by
  have h : HasFDerivAt (fun y => shearVelocity (t, y)) shear x := by
    have := shear.hasFDerivAt (x := x)
    simpa [shearVelocity] using this
  rw [h.fderiv]
  simp [Matrix.trace, Fin.sum_univ_three, patchDeformationMatrix, shear_apply]

lemma shearFlow_zero (a : Fin 3 → ℝ) : shearFlow (0, a) = a := by simp [shearFlow]

/-- Non-vacuity and known answer: the shear at `t = 0` with `B = id`. -/
example (a : Fin 3 → ℝ) :
    (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (eulerVorticity shearVelocity (0, shearFlow (0, a))) =
      ![0, 0, -1] := by
  rw [helmholtz_material_vorticity_of_euler shearVelocity (fun _ => 0) shearVelocity_contDiff
    contDiff_const (fun q i => by simpa using shear_euler q i) shear_incompressible shearFlow
    shearFlow_contDiff shearFlow_zero shear_flow 0 a (ContinuousLinearMap.id ℝ _)
    (by rw [material_deformation_initial shearFlow shearFlow_contDiff shearFlow_zero a]; rfl),
    shear_vorticity]

/-- Non-vacuity of the zero-vorticity corollary: the fluid at rest, identity flow map. -/
example (t : ℝ) (a : Fin 3 → ℝ) :
    eulerVorticity (fun _ : ℝ × (Fin 3 → ℝ) => (0 : Fin 3 → ℝ)) (t, Prod.snd (t, a)) = 0 := by
  refine helmholtz_preserves_zero_vorticity_of_euler (fun _ => 0) (fun _ => 0) contDiff_const
    contDiff_const (fun q i => by simp) (fun t x => by simp [patchDeformationMatrix, Matrix.trace])
    Prod.snd contDiff_snd (fun a => rfl) (fun t a => by simp [fderiv_snd]) t a ?_
  simp [eulerVorticity, cartesianCurl, patchDeformationMatrix]

end CoelestisTest.ContinuumMechanics.HelmholtzMaterialVorticityEuler
