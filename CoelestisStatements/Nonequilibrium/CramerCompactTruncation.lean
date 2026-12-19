import Mathlib

/-!
# NE-18 · Compact truncation for the lower Cramér bound

The restricted measures are not renormalized. A strict exponential lower
test holds eventually on every compact tilt interval, including tilts for
which the original exponential moment diverges. The compactness argument
is what permits slopes beyond the derivative range of the original CGF.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every exponential is integrable on a bounded sample window. -/
theorem cramer_window_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hy : Measurable Y) (N : ℕ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω)) (μ.restrict {ω | |Y ω| ≤ N}) := by
  sorry

/-- The strict Legendre upper test at x can be realized by a single
bounded restriction simultaneously for all tilts of size at most R. -/
theorem cramer_compact_truncation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hy : Measurable Y) (x r R : ℝ)
    (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∃ N : ℕ, ∀ t ∈ Icc (-R) R,
      Real.exp (t * x - r) < mgf Y (μ.restrict {ω | |Y ω| ≤ N}) t := by
  sorry

end Coelestis.Nonequilibrium
