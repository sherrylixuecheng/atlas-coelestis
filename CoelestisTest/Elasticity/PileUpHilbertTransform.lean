import Coelestis.Elasticity.PileUpHilbertTransform

/-! Tests for EA-13's continuum pile-up. -/

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity MeasureTheory Filter Set Topology

/-! Non-vacuity: the hypotheses `0 < d`, `0 < x < d` hold at `d = 1`, `x = 1/2`. -/
example : Tendsto (fun ε => ∫ s in Ioo 0 1 \ Icc (1 / 2 - ε) (1 / 2 + ε),
    pileUpDensity 1 s / (1 / 2 - s)) (𝓝[>] 0) (𝓝 Real.pi) :=
  pileUpDensity_hilbert_pv 1 (1 / 2) one_pos ⟨by norm_num, by norm_num⟩

/-! Known answers for the density. -/
example : pileUpDensity 5 1 = 2 := by
  rw [pileUpDensity, show ((5 : ℝ) - 1) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : pileUpDensity 4 2 = 1 := by
  rw [pileUpDensity, show ((4 : ℝ) - 2) / 2 = 1 by norm_num, Real.sqrt_one]

/-! Known answer: on a segment of length `2` the normalized density integrates to `π`. -/
example : (∫ s in Ioo 0 2, pileUpDensity 2 s) = Real.pi := by
  rw [pileUpDensity_integral 2 two_pos]; ring

/-! Known answer: unit edge pile-up (`μ = b = τ = d = 1`, `ν = 0`) holds `π` dislocations. -/
example : (∫ s in Ioo 0 1, 1 / (Real.pi * (1 * 1 / (2 * Real.pi * (1 - 0)))) * pileUpDensity 1 s) =
    Real.pi := by
  rw [pileUp_edge_count 1 1 0 1 1 one_pos one_pos (by norm_num) one_pos]; ring

end CoelestisTest.Elasticity
