import Coelestis.MaterialsResponse.StonerWohlfarthMetastableThreshold

/-!
# Tests for MR-16 · Metastable threshold

1. Inside: `a = b = 1/2` (field `(1/8, 1/8)`) has a metastable minimum.
2. Outside: `a = b = 1` has none.
3. On the astroid: `a = 3/5`, `b = 4/5` has none.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

/-- Test 1: a weak oblique field keeps the metastable minimum. -/
example : ∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧
    IsLocalMin (swEnergy ((1 / 2) ^ 3) ((1 / 2) ^ 3)) θ :=
  sw_metastable_minimum_exists (by norm_num) (by norm_num) (by norm_num)

/-- Test 2: a strong oblique field removes it. -/
example : ¬ ∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧
    IsLocalMin (swEnergy (1 ^ 3) (1 ^ 3)) θ := fun h =>
  absurd ((sw_metastable_minimum_iff one_pos one_pos).mp h) (by norm_num)

/-- Test 3: it has already disappeared at the astroid field itself. -/
example : ¬ ∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧
    IsLocalMin (swEnergy ((3 / 5) ^ 3) ((4 / 5) ^ 3)) θ := fun h =>
  absurd ((sw_metastable_minimum_iff (by norm_num) (by norm_num)).mp h) (by norm_num)

end Coelestis.MaterialsResponse.Test
