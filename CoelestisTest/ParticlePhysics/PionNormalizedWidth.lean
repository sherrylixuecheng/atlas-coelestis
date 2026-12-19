import Coelestis.ParticlePhysics.PionNormalizedWidth

/-! PP-18 · A kinematically allowed massive charged lepton and known spin sum. -/
set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : pionRadialEnergy 3 4 = 9 := by
  unfold pionRadialEnergy
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : pionWeakAmplitudeSq 1 1 9 5 4 4 0 0 = 1296 := by
  unfold pionWeakAmplitudeSq
  rw [pion_weyl_helicity 9 3 5 4 4 0 0 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Coelestis.ParticlePhysics
