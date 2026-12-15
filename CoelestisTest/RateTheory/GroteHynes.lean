import Coelestis.RateTheory.GroteHynes
import Mathlib.Tactic.NormNum

/-!
# RT-11 · Grote–Hynes rate tests

Use `6 / (s + 1)`, the transform of the single-exponential memory kernel
`6 exp(-t)`. At barrier frequency two, the reactive frequency is one.
-/

namespace Coelestis.RateTheory.Test

open Set

private noncomputable def exponentialFriction (s : ℝ) : ℝ := 6 / (s + 1)

private theorem exponentialFriction_reactive :
    (0 : ℝ) < 1 ∧ 1 = 2 ^ 2 / (1 + exponentialFriction 1) := by
  norm_num [exponentialFriction]

example : ∃! reactive : ℝ, 0 < reactive ∧
    reactive = 2 ^ 2 / (reactive + exponentialFriction reactive) := by
  have hDenominator : ∀ s : ℝ, 0 ≤ s → 0 < s + 1 := fun s hs =>
    add_pos_of_nonneg_of_pos hs zero_lt_one
  refine groteHynesReactiveFrequency_existsUnique 2 exponentialFriction (by norm_num)
    (fun s hs => div_nonneg (by norm_num) (hDenominator s hs).le) ?_ ?_
  · exact continuous_id.continuousOn.mul
      (continuousOn_const.div (continuous_id.add continuous_const).continuousOn
        fun s hs => (hDenominator s hs).ne')
  · intro x hx y hy hxy
    simp only [exponentialFriction, ← mul_div_assoc]
    apply (div_le_div_iff₀ (hDenominator x hx) (hDenominator y hy)).2
    nlinarith only [hxy]

example : groteHynesTransmission 2 1 = 1 / 2 := by
  have hTransmission := (groteHynesTransmission_eq_and_bounds 2 1 exponentialFriction
    (by norm_num) exponentialFriction_reactive.1 (by norm_num [exponentialFriction])
    exponentialFriction_reactive.2).1
  rw [hTransmission]
  norm_num [exponentialFriction]

example : groteHynesRate 2 1 8 = 4 := by
  norm_num [groteHynesRate, groteHynesTransmission]

end Coelestis.RateTheory.Test
