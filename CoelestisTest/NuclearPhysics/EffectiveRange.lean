import Coelestis.NuclearPhysics.EffectiveRange

/-!
# Tests for NP-10 · Effective-range expansion of the s-wave phase shift

1. **The hypotheses can hold together**: `R = 1` and `k = 1/2` satisfy `R > 0`, `k ≠ 0` and
   `|k| R ≤ 1`, the hypotheses of `hardSphere_kcot_bound`.
2. **Known answer**: the hard-sphere phase shift of radius `2` at `k = 3` is `δ = −6`.
3. **Known answer**: a hard sphere of radius `3` has scattering length `a = 3` and effective
   range `r₀ = 2`.
4. **Known answer**: the wrong pair `(a, r₀) = (3, 3)` is not an effective-range expansion of the
   radius-`3` hard sphere, so the definition is not vacuous.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics

/-- Test 1: the hypotheses of `hardSphere_kcot_bound` hold together. -/
example : (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧ |(1 / 2 : ℝ)| * 1 ≤ 1 := by
  refine ⟨one_pos, by norm_num, ?_⟩
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Test 2: `δ(3) = −3 · 2 = −6` for a hard sphere of radius `2`. -/
example : hardSpherePhaseShift 2 3 = -6 := by
  norm_num [hardSpherePhaseShift]

/-- Test 3: radius `3` gives `a = 3` and `r₀ = 2 · 3 / 3 = 2`. -/
example : HasEffectiveRange (hardSpherePhaseShift 3) 3 2 := by
  have h := hardSphere_hasEffectiveRange (R := 3) (by norm_num)
  norm_num at h
  exact h

/-- Test 4: `(3, 3)` is not the effective-range pair of the radius-`3` hard sphere. -/
example : ¬ HasEffectiveRange (hardSpherePhaseShift 3) 3 3 := by
  intro hexp
  have := (hardSphere_scatteringLength_effectiveRange (by norm_num) hexp).2
  norm_num at this

end Coelestis.NuclearPhysics.Test
