import Coelestis.Elasticity.DislocationPileUpThresholdStaircase

/-!
# EA-13 · A finite fitting-rule answer

The greatest fitting index is 1 for available width 1 when d₁=1 and all
other test extents are n+2. The adjacent next site exceeds that width.
-/

set_option autoImplicit false
open Filter

namespace Coelestis.Elasticity

example : pileUpStaircaseIndex (fun n => if n = 1 then (1 : ℝ) else (n : ℝ) + 2) 1 = 1 := by
  let d (n : ℕ) : ℝ := if n = 1 then 1 else (n : ℝ) + 2
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hnat
    by_cases h : n = 1
    · subst n
      simp [d]
    · simp [d, h]
  have hfit : ∃ n, d n ≤ 1 := ⟨1, by simp [d]⟩
  have h := (pileUp_staircase_index_fits d hd 1 hfit).1
  change pileUpStaircaseIndex d 1 = 1
  by_contra hn
  simp [d, hn] at h
  have hpos : 0 ≤ (pileUpStaircaseIndex d 1 : ℝ) := Nat.cast_nonneg _
  linarith

end Coelestis.Elasticity
