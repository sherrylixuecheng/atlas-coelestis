import Coelestis.QuantumFieldTheory.ScalarBubbleCut

/-! # QF-32 · Normal threshold of the equal-mass bubble at `m = 1`, `s = 5`

Witness (W): `scalar_bubble_normal_cut` at mass `m = 1` and timelike `s = 5 > 4m²`; the
pointwise jump theorem below threshold (`y = -1/4`, the denominator at `x = 1/2`) and outside
the cut (`y = 2`).

Known answers (K): the Feynman denominator at `x = 1/2` is `1 - 5/4 = -1/4`; the regulated
jump at the threshold value `y = 0` is exactly `π i` for every regulator; the jump tends to
`2π i` for `y < 0` and to `0` for `y > 0`; and the cut equals `2π √(1/5) i`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex Filter
open scoped Topology

-- Known answer: the denominator at the midpoint of the Feynman interval.
example : scalarBubbleDenominator 1 5 (1 / 2) = -1 / 4 := by
  norm_num [scalarBubbleDenominator]

-- Known answer: at the threshold value `y = 0` the jump is `π i` at every regulator.
example (n : ℕ) : scalarBubbleLogJump 0 n = (Real.pi : ℂ) * I := by
  rw [scalar_bubble_logJump_phase]
  have hε : 0 < scalarBubbleRegulator n := by unfold scalarBubbleRegulator; positivity
  have hz : (⟨0, scalarBubbleRegulator n⟩ : ℂ) = (scalarBubbleRegulator n : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hz, Complex.arg_ofReal_mul hε, Complex.arg_I]
  push_cast
  ring

-- Known answer: inside the cut (`y = -1/4 < 0`) the jump tends to `2π i`.
example : Tendsto (scalarBubbleLogJump (-1 / 4)) atTop (𝓝 ((2 * Real.pi : ℂ) * I)) := by
  have h := scalar_bubble_logJump_pointwise (-1 / 4) (by norm_num)
  rwa [if_pos (by norm_num)] at h

-- Known answer: outside the cut (`y = 2 > 0`) the jump tends to `0`.
example : Tendsto (scalarBubbleLogJump 2) atTop (𝓝 0) := by
  have h := scalar_bubble_logJump_pointwise 2 (by norm_num)
  rwa [if_neg (by norm_num)] at h

-- Witness: the normal-threshold cut at `m = 1`, `s = 5`, with value `2π √(1/5) i`.
example : Tendsto (fun n : ℕ => ∫ x in Set.Icc (0 : ℝ) 1,
      scalarBubbleLogJump (scalarBubbleDenominator 1 5 x) n) atTop
      (𝓝 (((2 * Real.pi * Real.sqrt (1 / 5) : ℝ) : ℂ) * I)) := by
  have h := scalar_bubble_normal_cut 1 5 one_pos (by norm_num)
  have hval : (1 : ℝ) - 4 * 1 ^ 2 / 5 = 1 / 5 := by norm_num
  rwa [hval] at h

end Coelestis.QuantumFieldTheory
