import Coelestis.AMOPhysics.FanoContinuityCounterexample

/-! # AM-82.1 · The logarithmic cusp is continuous and positive across an interior point -/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

example : (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ Continuous fanoLogCuspDensity ∧
    ∀ u ∈ Icc (-1 : ℝ) 1, 0 < fanoLogCuspDensity u := by
  rcases fano_continuous_density_no_boundary with ⟨hContinuous, hPositive, _⟩
  exact ⟨by norm_num, zero_lt_one, hContinuous, fun u _ => hPositive u⟩

example : fanoLogCuspDensity 0 = 1 ∧ fanoLogCuspDensity 1 = 2 := by
  norm_num [fanoLogCuspDensity]

end Coelestis.AMOPhysics
