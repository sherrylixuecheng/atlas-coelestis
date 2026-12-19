import Coelestis.ParticlePhysics.PionLeptonicRatio
import Mathlib.Tactic.NormNum

/-! # PP-38, supporting PP-18 · A rest-frame witness with an exact width ratio -/

namespace Coelestis.ParticlePhysics

-- Masses (5, 1, 3) and a unit common coefficient give two open channels.
example : 0 < (576 / 25 : ℝ) ∧ (144 / 25 : ℝ) / (576 / 25) = 1 / 4 := by
  have hRatio := pion_leptonic_width_ratio 5 1 3 (12 / 5) (8 / 5)
    (13 / 5) (17 / 5) 1 (144 / 25) (576 / 25)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hRatio.1, hRatio.2.trans ?_⟩
  norm_num

end Coelestis.ParticlePhysics
