import Coelestis.Astrophysics.KillingChartRegularity

/-!
# AC-36 · Tests

The clock is evaluated at zero, and the chart theorem is applied to the product map on `ℝ × ℝ`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

/-- Known answer: the clock starts at zero. -/
example : oscillatingClock 0 = 0 := by simp [oscillatingClock]

/-- Known answer: the correction vanishes at `t = 1/π`. -/
example : oscillatingClock Real.pi⁻¹ = Real.pi⁻¹ := by simp [oscillatingClock]

/-- No local homeomorphism agrees with `(t, x) ↦ (c t, x)`. -/
example (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (h : ((0 : ℝ), (0 : ℝ)) ∈ e.source) :
    (e : ℝ × ℝ → ℝ × ℝ) ≠ fun p => (oscillatingClock p.1, p.2) :=
  no_local_chart_along_oscillatingClock (γ := fun s => (s, 0))
    (Filter.Eventually.of_forall fun _ => rfl) e h

end CoelestisTest.Astrophysics
