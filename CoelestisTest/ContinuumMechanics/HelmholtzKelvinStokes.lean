import Coelestis.ContinuumMechanics.HelmholtzKelvinStokes
import CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# Tests for FL-07 · Helmholtz's second theorem by the Kelvin + Stokes route

* Known answers for the polar chart: the centre `r = 0` is mapped to `P(0, 0)` for every angle,
  and the angles `0` and `2π` give the same boundary point `P(1, 0)`; these are the two facts
  the disk case of Stokes' theorem uses.
* Known answer for Stokes on a rectangle: for the constant field `u = (1, 0, 0)` (zero curl)
  and the plane `S(p, q) = (p, q, 0)` over the unit square, the four edge integrals cancel.
* Non-vacuity: every hypothesis of `helmholtz_disk_flux_via_kelvin` and of the headline
  `helmholtz_disk_flux_of_euler` holds for the fluid at rest (`U = 0`, `h = Q = 0`,
  `X(t, a) = a`) and the flat unit disk.
* Non-vacuity with nonzero vorticity: both theorems apply directly to the plane shear
  `u(t, x) = (x₁, 0, 0)` (vorticity `(0, 0, −1)`, zero acceleration potential) with its explicit
  flow map `X(t, a) = a + t (a₁, 0, 0)` and the flat unit disk.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzKelvinStokes

open Coelestis.ContinuumMechanics Coelestis.Plasma Real
open scoped Matrix

/-- The horizontal plane `(p, q) ↦ (p, q, 0)`. -/
noncomputable def planePatch : ℝ × ℝ →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 0 1 : Fin 3 → ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 1 1 : Fin 3 → ℝ)

theorem polarPatch_centre (P : ℝ × ℝ → Fin 3 → ℝ) (θ : ℝ) :
    polarPatch P (0, θ) = P (0, 0) := by
  simp [polarPatch]

theorem polarPatch_closed (P : ℝ × ℝ → Fin 3 → ℝ) :
    polarPatch P (1, 2 * π) = P (1, 0) ∧ polarPatch P (1, 0) = P (1, 0) := by
  simp [polarPatch, cos_two_pi, sin_two_pi]

/-- Known answer: Stokes for a constant field over the unit square of the plane; the flux of
the zero curl is `0`, so the four edge integrals of `u · ∂S` cancel. -/
theorem stokes_constant_field :
    ((∫ x in (0 : ℝ)..1, (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ fderiv ℝ planePatch (x, 0) (1, 0)) -
      (∫ x in (0 : ℝ)..1, (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ fderiv ℝ planePatch (x, 1) (1, 0)) +
      (∫ y in (0 : ℝ)..1, (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ fderiv ℝ planePatch (1, y) (0, 1)) -
      ∫ y in (0 : ℝ)..1, (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ fderiv ℝ planePatch (0, y) (0, 1)) = 0 := by
  have h := stokes_rectangle (fun _ => ![1, 0, 0]) contDiff_const planePatch
    planePatch.contDiff 0 1 0 1
  rw [← h]
  simp [fderiv_const_apply, patchDeformationMatrix, cartesianCurl, materialFluxFrame,
    Matrix.det_fin_three]

/-- Non-vacuity of the headline: the fluid at rest and the flat unit disk. -/
theorem rest_disk_flux (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity (fun _ => 0) (t, (t, polarPatch planePatch (r, θ)).2))
        (fderiv ℝ (fun w => (t, polarPatch planePatch w).2) (r, θ) (1, 0))
        (fderiv ℝ (fun w => (t, polarPatch planePatch w).2) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity (fun _ => 0) (s, (s, polarPatch planePatch (r, θ)).2))
        (fderiv ℝ (fun w => (s, polarPatch planePatch w).2) (r, θ) (1, 0))
        (fderiv ℝ (fun w => (s, polarPatch planePatch w).2) (r, θ) (0, 1))).det := by
  refine helmholtz_disk_flux_via_kelvin (fun _ => 0) contDiff_const (fun _ _ => 0)
    (fun _ => differentiable_const 0) (fun t x => ?_) Prod.snd contDiff_snd (fun t a => ?_)
    planePatch planePatch.contDiff s t
  · funext i
    simp [ContinuumMechanics.Fluids.accel, ContinuumMechanics.Fluids.matDeriv,
      ContinuumMechanics.Fluids.dt, ContinuumMechanics.Fluids.grad, ContinuumMechanics.Korn.pd]
  · rw [fderiv_snd]
    rfl

/-- Non-vacuity of the Euler-form headline: the fluid at rest with `Q = 0`. -/
theorem rest_disk_flux_euler (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity (fun _ => 0) (t, (t, polarPatch planePatch (r, θ)).2))
        (fderiv ℝ (fun w => (t, polarPatch planePatch w).2) (r, θ) (1, 0))
        (fderiv ℝ (fun w => (t, polarPatch planePatch w).2) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity (fun _ => 0) (s, (s, polarPatch planePatch (r, θ)).2))
        (fderiv ℝ (fun w => (s, polarPatch planePatch w).2) (r, θ) (1, 0))
        (fderiv ℝ (fun w => (s, polarPatch planePatch w).2) (r, θ) (0, 1))).det := by
  refine helmholtz_disk_flux_of_euler (fun _ => 0) (fun _ => 0) contDiff_const
    (differentiable_const 0) (fun q i => by simp) Prod.snd contDiff_snd (fun t a => ?_)
    planePatch planePatch.contDiff s t
  rw [fderiv_snd]
  rfl

open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity in
/-- Non-vacuity of the Euler-form headline with nonzero vorticity: the plane shear, its explicit
flow map and the flat unit disk. -/
theorem shear_disk_flux_euler (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (t, shearFlow (t, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (s, shearFlow (s, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (0, 1))).det :=
  helmholtz_disk_flux_of_euler shearVelocity (fun _ => 0) (shearVelocity_contDiff.of_le (by norm_num))
    (differentiable_const 0) shear_euler shearFlow shearFlow_contDiff shear_flow
    planePatch planePatch.contDiff s t

open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity in
/-- Non-vacuity of the Kelvin-form theorem with nonzero vorticity: the plane shear, whose
acceleration is `−∇0`, its explicit flow map and the flat unit disk. -/
theorem shear_disk_flux_kelvin (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (t, shearFlow (t, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (t, polarPatch planePatch w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity shearVelocity (s, shearFlow (s, polarPatch planePatch (r, θ))))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => shearFlow (s, polarPatch planePatch w)) (r, θ) (0, 1))).det :=
  helmholtz_disk_flux_via_kelvin shearVelocity (shearVelocity_contDiff.of_le (by norm_num))
    (fun _ _ => 0) (fun _ => differentiable_const 0)
    (fun t x => euler_accel_eq_neg_grad shearVelocity (fun _ => 0) shearVelocity.differentiable
      (differentiable_const 0) shear_euler t x)
    shearFlow shearFlow_contDiff shear_flow planePatch planePatch.contDiff s t

end CoelestisTest.ContinuumMechanics.HelmholtzKelvinStokes
