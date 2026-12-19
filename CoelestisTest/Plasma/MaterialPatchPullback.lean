import Coelestis.Plasma.MaterialPatchPullback

set_option autoImplicit false
namespace Coelestis.Plasma

open scoped Matrix

example : patchDeformationMatrix (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) *ᵥ (fun _ => 1) =
    (fun _ => 1) := by
  simp [patch_deformation_mulVec]


example : (materialFluxFrame (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] ![0, 0, 1]).det = 1 := by
  norm_num [Matrix.det_fin_three, materialFluxFrame]

end Coelestis.Plasma
