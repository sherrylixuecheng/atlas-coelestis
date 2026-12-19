import Mathlib.Probability.Moments.Basic

/-!
# NE-18 · Chernoff bounds for finite sums of real-valued independent samples

Mathlib's independence theorems give integrability and additivity of
the cumulant generating function under one-coordinate exponential
integrability. Apply Chernoff at the threshold n a. Positive and
negative tilt parameters give the right and left tails separately.
The law may be continuous. These finite-sample inequalities are the
one-sided upper-bound ingredients before optimizing over the tilt.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Coelestis.Nonequilibrium

theorem cramer_chernoff_product {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (Y : Ω → ℝ) (hident : ∀ i, IdentDistrib (X i) Y μ μ)
    (a t : ℝ) (hmgf : Integrable (fun ω => Real.exp (t * Y ω)) μ) :
    let S := ∑ i ∈ s, X i
    let ub := Real.exp ((s.card : ℝ) * (cgf Y μ t - t * a))
    (0 ≤ t → μ.real {ω | (s.card : ℝ) * a ≤ S ω} ≤ ub) ∧
    (t ≤ 0 → μ.real {ω | S ω ≤ (s.card : ℝ) * a} ≤ ub) := by
  sorry
end Coelestis.Nonequilibrium
