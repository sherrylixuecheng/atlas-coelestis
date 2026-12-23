import Coelestis.ParticlePhysics.PionNormalizedWidth

/-! PP-16 · A kinematically allowed massive charged lepton and known spin sum. -/
set_option autoImplicit false
namespace Coelestis.ParticlePhysics

private theorem shell_3_4 : pionRadialEnergy 3 4 = 9 := by
  unfold pionRadialEnergy
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : pionWeakAmplitudeSq 1 1 9 5 4 4 0 0 = 1296 := by
  unfold pionWeakAmplitudeSq
  rw [pion_weyl_helicity 9 3 5 4 4 0 0 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity: lepton mass 3 and momentum 4 sit on the mass shell of a pion of mass 9,
and the constant direction `(4, 0, 0)` has length `p = 4`; the width formula applies. -/
example :=
  pion_leptonic_normalized_width 1 1 9 3 4 (by norm_num) (by norm_num) shell_3_4
    (fun _ _ => 4) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => by norm_num)

/-- Known answer of the closed form for these values: `81 (1 - 1/9)² / (8π) = 8/π`. -/
example : (1 : ℝ) ^ 2 * 1 ^ 2 * 9 * 3 ^ 2 * (1 - 3 ^ 2 / 9 ^ 2) ^ 2 / (8 * Real.pi) =
    8 / Real.pi := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

end Coelestis.ParticlePhysics
