import Coelestis.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# Tests for FL-07 · Helmholtz's vortex theorems from the barotropic Euler equations

Plane shear flow `u = (x₁, 0, 0)` is a steady Euler solution with constant pressure. Its
vorticity is `(0, 0, −1)` (known answer), and with the flow map `X(t, a) = (a₀ + t a₁, a₁, a₂)`,
unit density and zero pressure, enthalpy and body potential, every hypothesis of the headline
flux theorem holds (non-vacuity witness).
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity

open Coelestis.ContinuumMechanics Coelestis.Plasma MeasureTheory

/-- The shear map `x ↦ (x₁, 0, 0)`. -/
noncomputable def shear : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (![ContinuousLinearMap.proj 1, 0, 0] : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)) i

/-- Shear velocity `u(t, x) = (x₁, 0, 0)` as a continuous linear map of `(t, x)`. -/
noncomputable def shearVelocity : ℝ × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  shear.comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))

/-- Flow map of the shear, `X(t, a) = a + t (a₁, 0, 0)`. -/
noncomputable def shearFlow (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ := q.2 + q.1 • shear q.2

lemma shear_apply (x : Fin 3 → ℝ) : shear x = ![x 1, 0, 0] := by
  funext i
  fin_cases i <;> simp [shear]

lemma shearVelocity_contDiff : ContDiff ℝ 2 (shearVelocity : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) :=
  shearVelocity.contDiff

lemma shearFlow_hasFDerivAt (q : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt shearFlow
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) +
        (q.1 • shear.comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) +
          (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight (shear q.2))) q := by
  have hs := (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt (x := q)
  have hf := (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt (x := q)
  have hS := (shear.comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).hasFDerivAt (x := q)
  exact hs.add (hf.smul hS)

lemma shearFlow_contDiff : ContDiff ℝ 2 shearFlow := by
  unfold shearFlow
  exact contDiff_snd.add (contDiff_fst.smul (shear.contDiff.comp contDiff_snd))

/-- Known answer: the vorticity of the shear `u = (x₁, 0, 0)` is `(0, 0, −1)`. -/
theorem shear_vorticity (q : ℝ × (Fin 3 → ℝ)) :
    eulerVorticity shearVelocity q = ![0, 0, -1] := by
  have h : HasFDerivAt (fun y => shearVelocity (q.1, y)) shear q.2 := by
    have := shear.hasFDerivAt (x := q.2)
    simpa [shearVelocity] using this
  rw [eulerVorticity, h.fderiv]
  funext m
  fin_cases m <;>
    simp [cartesianCurl, patchDeformationMatrix, shear_apply, Pi.single_apply]

/-- The steady shear solves the Euler equations with zero acceleration potential. -/
theorem shear_euler (q : ℝ × (Fin 3 → ℝ)) (i : Fin 3) :
    fderiv ℝ shearVelocity q (1, 0) i + fderiv ℝ shearVelocity q (0, shearVelocity q) i =
      -fderiv ℝ (fun _ : ℝ × (Fin 3 → ℝ) => (0 : ℝ)) q (0, Pi.single i 1) := by
  rw [shearVelocity.fderiv]
  fin_cases i <;> simp [shearVelocity, shear_apply]

/-- The shear flow map follows the shear velocity. -/
theorem shear_flow (t : ℝ) (a : Fin 3 → ℝ) :
    fderiv ℝ shearFlow (t, a) (1, 0) = shearVelocity (t, shearFlow (t, a)) := by
  rw [(shearFlow_hasFDerivAt (t, a)).fderiv]
  simp [shearVelocity, shearFlow, shear_apply, Matrix.vecHead, Matrix.vecTail]

/-- Non-vacuity: every hypothesis of the headline flux theorem holds for the shear flow with
unit density and zero pressure, enthalpy and body potential, for any parametrized surface. -/
theorem shear_flux_constant (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (eulerVorticity shearVelocity (t, shearFlow (t, S z)))
      (fderiv ℝ (fun w => shearFlow (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => shearFlow (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (eulerVorticity shearVelocity (s, shearFlow (s, S z)))
      (fderiv ℝ (fun w => shearFlow (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => shearFlow (s, S w)) z (0, 1))).det ∂m :=
  helmholtz_barotropic_vorticity_flux shearVelocity (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) shearVelocity_contDiff contDiff_const contDiff_const (fun _ => one_pos)
    (fun q i => by simpa using shear_euler q i)
    (fun q i => by simp)
    shearFlow shearFlow_contDiff shear_flow S hS m s t

end CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
