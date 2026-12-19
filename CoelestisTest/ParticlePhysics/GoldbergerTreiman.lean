import Coelestis.ParticlePhysics.GoldbergerTreiman
import Mathlib.Tactic.FieldSimp

/-! A nonzero pion pole and nonzero regular background with a varying axial form factor. -/

open Filter Topology

namespace CoelestisTest.ParticlePhysics

example : (3 : ℝ) * (fun t : ℝ => 4 + t) 0 = 2 * 6 := by
  apply Coelestis.ParticlePhysics.goldberger_treiman_chiral 3 2 6
    (fun t => 4 + t) (fun t => -24 / t - 6) (fun _ => -6)
  · exact (continuous_const.add continuous_id).continuousWithinAt
  · exact continuousWithinAt_const
  · have hNegative : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    filter_upwards [hNegative] with t ht
    have ht' : t ≠ 0 := ne_of_lt ht
    field_simp
    ring
  · filter_upwards with t
    norm_num [sub_eq_add_neg]

end CoelestisTest.ParticlePhysics
