import Coelestis.ContinuumMechanics.HelmholtzVortexFlow

/-! # FL-47 tests

* The original stationary-flow example (uniform vorticity) is kept.
* A moving flow: uniform translation `X(s, a) = a + 2s` with velocity `V = 2` transports the
  non-uniform vorticity profile `ω(s, x) = x - 2s`. Every hypothesis of
  `helmholtz_vorticity_cauchy_of_flow` is discharged, and the volume-preservation theorem is
  applied to the same translation with a concrete basis of `ℝ`.
* Known answer: the deformation of the translation is the identity (`D X · 1 = 1`). -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (t a c : ℝ) :
    materialDeformation (Prod.snd : ℝ × ℝ → ℝ) t a c = c := by
  refine helmholtz_vorticity_cauchy_of_flow Prod.snd (fun _ => 0) (fun _ => c)
    contDiff_snd contDiff_const (fun _ => rfl) ?_ ?_ t a
  · intro s x
    rw [fderiv_snd] <;> rfl
  · intro s x
    simpa [materialDeformation] using (hasDerivAt_const s c)

/-- Uniform translation with speed `2`. -/
private noncomputable def shift : ℝ × ℝ → ℝ := fun p => p.2 + p.1 • (2 : ℝ)

private theorem shift_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.2 + q.1 • (2 : ℝ))
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 : ℝ)) p :=
  hasFDerivAt_snd.add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).smul_const (2 : ℝ))

private theorem shift_contDiff : ContDiff ℝ 2 shift := by
  unfold shift
  fun_prop

private theorem shift_zero (a : ℝ) : shift (0, a) = a := by
  simp [shift]

private theorem shift_flow (s a : ℝ) :
    fderiv ℝ shift (s, a) (1, 0) = (fun _ : ℝ × ℝ => (2 : ℝ)) (s, shift (s, a)) := by
  show fderiv ℝ (fun q : ℝ × ℝ => q.2 + q.1 • (2 : ℝ)) (s, a) (1, 0) = 2
  rw [(shift_hasFDerivAt (s, a)).fderiv]
  simp

private theorem const_deformation (s x : ℝ) :
    materialDeformation (fun _ : ℝ × ℝ => (2 : ℝ)) s x = 0 := by
  simp [materialDeformation]

/-- Headline theorem with a moving flow and a non-uniform transported vorticity. -/
example (t a : ℝ) :
    materialDeformation shift t a ((fun p : ℝ × ℝ => p.2 - 2 * p.1) (0, a)) =
      (fun p : ℝ × ℝ => p.2 - 2 * p.1) (t, shift (t, a)) := by
  refine helmholtz_vorticity_cauchy_of_flow shift (fun _ => 2) (fun p => p.2 - 2 * p.1)
    shift_contDiff contDiff_const shift_zero shift_flow ?_ t a
  intro s b
  rw [const_deformation, ContinuousLinearMap.zero_apply]
  refine (hasDerivAt_const s b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [shift, smul_eq_mul]
  ring

/-- Volume preservation for the translation, with the singleton basis of `ℝ`. -/
example (t a : ℝ) : (materialDeformation shift t a).det = 1 :=
  helmholtz_material_volume_preservation (Module.Basis.singleton (Fin 1) ℝ) shift
    (fun _ _ => 2) shift_contDiff (fun _ => differentiable_const 2) shift_zero shift_flow
    (fun _ _ => by simp [materialFlowDivergence]) t a

/-- Known answer: the translation does not deform, `D X(t, a) · 1 = 1`. -/
example (t a : ℝ) : materialDeformation shift t a 1 = 1 := by
  show (fderiv ℝ (fun q : ℝ × ℝ => q.2 + q.1 • (2 : ℝ)) (t, a)).comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = 1
  rw [(shift_hasFDerivAt (t, a)).fderiv]
  simp

end CoelestisTest.ContinuumMechanics
