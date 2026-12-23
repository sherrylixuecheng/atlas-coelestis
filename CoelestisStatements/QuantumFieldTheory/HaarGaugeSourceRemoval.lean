import Mathlib
import CoelestisStatements.QuantumFieldTheory.HaarLocalGauge

/-!
# QF-139 · Local source removal for Haar-averaged observables (part of QF-29)

Allow the configuration space and source to change with volume. The
reference measure is invariant under the local site action. The logarithm
of the Gibbs tilt can be extensive; only its variation along one orbit
must tend uniformly to zero. The site average and Gibbs integrals require
the indicated integrability hypotheses. No finiteness of the site group
or infinite-volume Gibbs state construction is required.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

/-- Bound the normalized reweighted expectation by the local oscillation. -/
theorem haar_gauge_source_bound {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Ω] [MulAction G Ω] (ν : Measure G) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsFiniteMeasure μ] (L A : Ω → ℝ) (M δ : ℝ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hw : Integrable (fun x => Real.exp (L x)) μ)
    (hz : 0 < ∫ x, Real.exp (L x) ∂μ)
    (hj : Integrable (fun p : G × Ω => Real.exp (L (p.1 • p.2)) * A (p.1 • p.2)) (ν.prod μ))
    (hi : ∀ x, Integrable (fun g : G => A (g • x)) ν)
    (hc : ∀ x, (∫ g : G, A (g • x) ∂ν) = 0)
    (ha : ∀ x, |A x| ≤ M) (hd : 0 ≤ δ)
    (hl : ∀ (g : G) x, |L (g • x) - L x| ≤ δ) :
    |(∫ x, Real.exp (L x) * A x ∂μ) / (∫ x, Real.exp (L x) ∂μ)| ≤
      (Real.exp δ - 1) * M := by
  sorry

/-- The bound is independent of volume, including along a simultaneous
thermodynamic and zero-source limit. -/
theorem haar_gauge_source_limit (expect δ : ℕ → ℝ) (M : ℝ)
    (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, |expect n| ≤ (Real.exp (δ n) - 1) * M) :
    Tendsto expect atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
