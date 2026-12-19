import CoelestisStatements.Nonequilibrium.CramerCompactTruncation

/-!
# NE-18 · Finding a nearly centered tilt without a steepness hypothesis

On a long compact interval the Legendre test controls the two secant
slopes from zero. Use the mean value theorem and the intermediate value
property to approach x from the side for which the rate only decreases.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- The sign condition on t(a−x) avoids a large-tilt loss. -/
theorem cramer_secant_tilt (L : ℝ → ℝ) (hL : Differentiable ℝ L)
    (hd : Continuous (deriv L)) (x r R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hlarge : r < R * δ) (h0 : L 0 ≤ 0)
    (ht : ∀ t ∈ Icc (-R) R, t * x - L t < r) :
    ∃ t, |deriv L t - x| < δ ∧ t * deriv L t - L t < r := by
  sorry

/-- A finite truncation whose tilt is inside the requested neighborhood. -/
theorem cramer_truncated_center {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hy : Measurable Y)
    (x r δ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∃ (N : ℕ) (t : ℝ),
      let ν := μ.restrict {ω | |Y ω| ≤ N}
      ν ≠ 0 ∧ |deriv (cgf Y ν) t - x| < δ ∧ t * deriv (cgf Y ν) t - cgf Y ν t < r := by
  sorry

end Coelestis.Nonequilibrium
