import Coelestis.ContinuumMechanics.ReynoldsC1Flow

/-! Stationary material labels give unit deformation and zero deformation rate. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (t a : ℝ) :
    materialDeformation (Prod.snd : ℝ × ℝ → ℝ) t a = ContinuousLinearMap.id ℝ ℝ := by
  unfold materialDeformation
  rw [fderiv_snd] <;> ext b <;> rfl

example (t a e : ℝ) :
    HasDerivAt (fun s => materialDeformation (Prod.snd : ℝ × ℝ → ℝ) s a e) 0 t := by
  have hflow (s b : ℝ) : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) (s, b) (1, 0) = 0 := by
    rw [fderiv_snd] <;> rfl
  simpa using material_deformation_c1_hasDerivAt Prod.snd (fun _ _ : ℝ => (0 : ℝ))
    contDiff_snd contDiff_const hflow t a e

end CoelestisTest.ContinuumMechanics
