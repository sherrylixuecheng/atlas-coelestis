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
