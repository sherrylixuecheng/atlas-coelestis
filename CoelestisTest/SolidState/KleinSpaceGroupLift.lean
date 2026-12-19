import Coelestis.SolidState.KleinSpaceGroupLift

open Coelestis.SolidState

example :
    ¬ ∃ p : ℚ, (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + 1 = p ∧
      (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + 2 = p := by
  rw [klein_affine_fixed_origin _ _ _ _ (by simp) (by simp) (by simp)]
  norm_num
