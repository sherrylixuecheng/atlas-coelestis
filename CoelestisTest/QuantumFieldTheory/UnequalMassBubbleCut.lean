import Coelestis.QuantumFieldTheory.UnequalMassBubbleCut

/-!
# Tests for QF-95 · unequal-mass scalar bubble discontinuity

Witness: `m₁ = 1`, `m₂ = 2`, `s = 10` satisfies every hypothesis of the
above-threshold theorems. Known answers: `λ(10, 1, 4) = 9`, the roots of
`D` are `1/2` and `4/5`, and the discontinuity is `-(6π/10) i`; at the
threshold `s = 9` it is `0`.
-/

set_option autoImplicit false

open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory.Test

/-- The hypotheses of the above-threshold theorems hold together. -/
private theorem witness_hypotheses : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ((1 : ℝ) + 2) ^ 2 < 10 := by
  norm_num

/-- Known answer: `λ(10, 1, 4) = 9`. -/
private theorem kallen_known : unequalBubbleKallen 10 ((1 : ℝ) ^ 2) ((2 : ℝ) ^ 2) = 9 := by
  norm_num [unequalBubbleKallen]

/-- Known answer: `D(1/2) = 0` and `D(4/5) = 0` for `m₁ = 1, m₂ = 2, s = 10`. -/
private theorem denominator_roots_known :
    unequalBubbleDenominator 1 2 10 (1 / 2) = 0 ∧ unequalBubbleDenominator 1 2 10 (4 / 5) = 0 := by
  norm_num [unequalBubbleDenominator]

/-- Known answer: the explicit roots are `1/2` and `4/5`. -/
private theorem roots_known :
    unequalBubbleRootLow 1 2 10 = 1 / 2 ∧ unequalBubbleRootHigh 1 2 10 = 4 / 5 := by
  have h : Real.sqrt (unequalBubbleKallen 10 ((1 : ℝ) ^ 2) ((2 : ℝ) ^ 2)) = 3 := by
    rw [kallen_known, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold unequalBubbleRootLow unequalBubbleRootHigh
  rw [h]
  norm_num

/-- Known answer: the discontinuity at `s = 10` is `-(6π/10) i`. -/
private theorem disc_known : unequalBubbleDiscLimit 1 2 10 = ((-(2 * Real.pi * 3 / 10)) : ℝ) * I := by
  have h : Real.sqrt (unequalBubbleKallen 10 ((1 : ℝ) ^ 2) ((2 : ℝ) ^ 2)) = 3 := by
    rw [kallen_known, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold unequalBubbleDiscLimit
  rw [ite_eq_right (by norm_num), h]

/-- Known answer: at the threshold `s = 9` the discontinuity vanishes. -/
private theorem disc_threshold_known : unequalBubbleDiscLimit 1 2 9 = 0 := by
  unfold unequalBubbleDiscLimit
  rw [ite_eq_left (by norm_num)]

/-- The main theorem applies to the witness. -/
example : Tendsto (unequalBubbleJump 1 2 10) (𝓝[>] 0)
    (𝓝 (((-(2 * Real.pi * 3 / 10)) : ℝ) * I)) := by
  rw [← disc_known]
  exact unequal_bubble_disc_tendsto 1 2 10 (by norm_num) (by norm_num)

/-- Known answer for the cut density at `W = √10`: `π · 3 / 20`. -/
private theorem density_known : unequalCutDensity 1 2 (Real.sqrt 10) = Real.pi * 3 / 20 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt (unequalBubbleKallen 10 ((1 : ℝ) ^ 2) ((2 : ℝ) ^ 2)) = 3 := by
    rw [kallen_known, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold unequalCutDensity
  rw [h10, h]
  ring

end Coelestis.QuantumFieldTheory.Test
