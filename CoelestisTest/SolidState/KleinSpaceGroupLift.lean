import Coelestis.SolidState.KleinSpaceGroupLift

open Coelestis.SolidState

example :
    ¬ ∃ p : ℚ, (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + 1 = p ∧
      (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + 2 = p := by
  rw [klein_affine_fixed_origin _ _ _ _ (by simp) (by simp) (by simp)]
  norm_num

/-- Two commuting reflections of the plane `ℚ²`, `A = diag(-1, 1)` and `B = diag(1, -1)`. -/
private abbrev reflA : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.prodMap (-LinearMap.id) LinearMap.id
private abbrev reflB : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- With translations `t = (1, 0)` and `u = (0, 1)` the relator conditions hold, so the two
affine reflections share a fixed origin (it is `(1/2, 1/2)`). -/
example : ∃ p : ℚ × ℚ, reflA p + (1, 0) = p ∧ reflB p + (0, 1) = p := by
  rw [klein_affine_fixed_origin _ _ _ _ (fun x => by simp) (fun x => by simp)
    (fun x => by simp)]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp

/-- With the glide component `t = (1, 1/2)` the condition `A t + t = 0` fails, so there
is no common fixed origin. -/
example : ¬ ∃ p : ℚ × ℚ, reflA p + (1, 1 / 2) = p ∧ reflB p + (0, 1) = p := by
  rw [klein_affine_fixed_origin _ _ _ _ (fun x => by simp) (fun x => by simp)
    (fun x => by simp)]
  rintro ⟨h, -, -⟩
  have h2 := congrArg Prod.snd h
  norm_num at h2
