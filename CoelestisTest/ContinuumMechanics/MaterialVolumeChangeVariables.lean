import Coelestis.ContinuumMechanics.MaterialVolumeChangeVariables
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Checks of the material-volume change of variables (FL-51)

Non-vacuity: the uniform stretch `X a = 2 a` of the reference interval `[0, 1]`
is differentiable, injective and orientation preserving, so the theorem applies.
Known answer: its Jacobian determinant is `2`, so every spatial integral over the
stretched interval equals twice the pulled-back reference integral.
-/

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open MeasureTheory Set

/-- The uniform stretch by `2` as a continuous linear map on `ℝ`. -/
private noncomputable abbrev stretch : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)

/-- Known answer: the stretch has Jacobian determinant `2`. -/
example : stretch.det = 2 := ContinuousLinearMap.det_toSpanSingleton 2

/-- Known answer: the stretch sends `3` to `6`. -/
example : stretch 3 = 6 := by
  norm_num [stretch, ContinuousLinearMap.toSpanSingleton_apply]

/-- The theorem applied to the stretch of `[0, 1]`: the Jacobian factor is `2`. -/
example (q : ℝ → ℝ) :
    (∫ x in stretch '' Icc (0 : ℝ) 1, q x) = ∫ a in Icc (0 : ℝ) 1, q (stretch a) * 2 := by
  have hmain := material_volume_change_variables volume (Icc (0 : ℝ) 1) measurableSet_Icc
    stretch (fun _ => stretch)
    (fun a _ => stretch.hasFDerivAt.hasFDerivWithinAt)
    (by
      intro a _ b _ hab
      have hmul : a * 2 = b * 2 := by
        simpa [stretch, ContinuousLinearMap.toSpanSingleton_apply] using hab
      linarith)
    (fun _ _ => by rw [ContinuousLinearMap.det_toSpanSingleton]; norm_num) q
  rwa [ContinuousLinearMap.det_toSpanSingleton] at hmain

end Coelestis.ContinuumMechanics
