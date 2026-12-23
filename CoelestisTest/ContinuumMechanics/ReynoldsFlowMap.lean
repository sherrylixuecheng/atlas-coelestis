import Coelestis.ContinuumMechanics.ReynoldsFlowMap

/-! The stationary flow has unit deformation and zero deformation rate. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (t a : ℝ) :
    materialDeformation (Prod.snd : ℝ × ℝ → ℝ) t a =
      ContinuousLinearMap.id ℝ ℝ := by
  unfold materialDeformation
  rw [fderiv_snd] <;> ext b <;> rfl

example (t a e : ℝ) :
    HasDerivAt (fun u => materialDeformation (Prod.snd : ℝ × ℝ → ℝ) u a e) 0 t := by
  have hflow (u b : ℝ) : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) (u, b) (1, 0) = 0 := by
    rw [fderiv_snd] <;> rfl
  simpa using (material_deformation_hasDerivAt Prod.snd (fun _ _ : ℝ => (0 : ℝ))
    contDiff_snd (fun _ => differentiable_const _) hflow t a e)

end CoelestisTest.ContinuumMechanics

-- Reynolds flow map / C¹ flow: exponential dilation X(s, a) = a eˢ with velocity v(x) = x.
namespace DilTest
open Coelestis.ContinuumMechanics

private noncomputable def dil : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp p.1

private theorem dil_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt dil (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (hasFDerivAt_snd (p := p)).mul ((hasFDerivAt_fst (p := p)).exp)

private theorem dil_contDiff : ContDiff ℝ 2 dil := by unfold dil; fun_prop

private theorem dil_flow (t a : ℝ) : fderiv ℝ dil (t, a) (1, 0) = id (dil (t, a)) := by
  rw [(dil_hasFDerivAt (t, a)).fderiv]
  simp [dil]

-- Known answer: the deformation is multiplication by eᵗ.
private theorem dil_deformation (t a e : ℝ) : materialDeformation dil t a e = Real.exp t * e := by
  simp [materialDeformation, (dil_hasFDerivAt (t, a)).fderiv]

example (t a e : ℝ) :
    HasDerivAt (fun u => materialDeformation dil u a e) (Real.exp t * e) t := by
  have h := material_deformation_hasDerivAt dil (fun _ => id) dil_contDiff
    (fun _ => differentiable_id) dil_flow t a e
  simpa [fderiv_id, dil_deformation] using h

end DilTest
