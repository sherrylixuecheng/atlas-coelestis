import Coelestis.MaterialsResponse.BlochWallCoercivitySharpness

/-!
# MR-22 · Known native threshold for a translated unit wall

For unit exchange and anisotropy and center two, a nonzero orthogonal
native H¹ trial has Rayleigh quotient in [1, 3/2). The coefficient one
is valid for every orthogonal variation, and three halves is invalid.
-/

set_option autoImplicit false
open SobolevSpace.GraphSpace

namespace Coelestis.MaterialsResponse

example :
    ∃ U : H1Space 1, blochWallH1Pairing U 1 1 2 = 0 ∧ 0 < blochWallH1Mass U ∧
      blochWallH1Mass U ≤ blochWallH1Square U 1 1 2 ∧
      blochWallH1Square U 1 1 2 < (3 / 2) * blochWallH1Mass U := by
  obtain ⟨U, hOrth, hM, hQ⟩ :=
    blochWall_H1_sharp_to_error 1 1 2 one_pos one_pos (1 / 2) (by norm_num)
  have hLower := (blochWall_H1_optimal_coercivity_constant 1 1 2 1 one_pos one_pos).2
    (by norm_num) U hOrth
  refine ⟨U, hOrth, hM, ?_, ?_⟩
  · simpa only [one_mul] using hLower
  · have he : (1 : ℝ) ^ 2 + 1 / 2 = 3 / 2 := by norm_num
    simpa only [he] using hQ

example :
    ¬ (∀ U : H1Space 1, blochWallH1Pairing U 1 1 2 = 0 →
      (3 / 2) * blochWallH1Mass U ≤ blochWallH1Square U 1 1 2) := by
  rw [blochWall_H1_optimal_coercivity_constant 1 1 2 (3 / 2) one_pos one_pos]
  norm_num

end Coelestis.MaterialsResponse
