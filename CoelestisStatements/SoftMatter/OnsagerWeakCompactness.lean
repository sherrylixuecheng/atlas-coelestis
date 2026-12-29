import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# PS-13 · Weak compactness for Onsager interaction and entropy constraints

On a compact metric orientation space, compare a probability measure's
pair energy for a continuous kernel with that of a reference probability.
Requiring a gain floor and bounding every continuous variational entropy
test by coupling times gain defines a weakly compact set. Weak continuity
of the pair energy follows from continuity of product probability measures.
For continuous strictly positive densities the entropy tests recover the
entropy integral, with the optimal test given by the logarithm of the
density. The orientation space can be the unit sphere. Identification
for general measures and a positive gain floor for minimizing sequences
are separate steps. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Pair energy saved relative to the reference probability measure. -/
noncomputable def onsagerWeakPairGain {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (K : C(X × X, ℝ)) (ν : ProbabilityMeasure X) : ℝ :=
  (∫ z, K z ∂(μ.prod μ).toMeasure) - ∫ z, K z ∂(ν.prod ν).toMeasure

/-- The entropy variational test dual to the integrand (r\log r-r+1). -/
noncomputable def onsagerWeakEntropyTest {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ ν : ProbabilityMeasure X) (φ : C(X, ℝ)) : ℝ :=
  (∫ x, φ x ∂ν.toMeasure) - ∫ x, (Real.exp (φ x) - 1) ∂μ.toMeasure

/-- Weak compactness of the entropy-constrained probability measures above a given gain floor. -/
theorem onsager_weak_gain_sublevel_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (K : C(X × X, ℝ))
    (δ c : ℝ) :
    IsCompact {ν | δ ≤ onsagerWeakPairGain μ K ν ∧
      ∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ c * onsagerWeakPairGain μ K ν} := by
  sorry

/-- The upper envelope of the continuous entropy tests is the entropy integral for a continuous
strictly positive density. The probability `ν` is the measure with this density relative to `μ`. -/
theorem onsager_weak_entropy_test_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : ProbabilityMeasure X) (f : C(X, ℝ))
    (hPos : ∀ x, 0 < f x)
    (hDensity : ν.toMeasure = μ.toMeasure.withDensity (fun x => ENNReal.ofReal (f x)))
    (b : ℝ) :
    (∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ b) ↔
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ.toMeasure) ≤ b := by
  sorry

end Coelestis.SoftMatter
