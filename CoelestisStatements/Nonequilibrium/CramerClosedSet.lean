import Mathlib

/-!
# NE-18 · Cramér upper bound for arbitrary closed subsets of the real line

For each nonnegative r strictly below the Legendre rate everywhere
on a closed set F, extract finitely many tilted half-lines covering F.
Two fixed exponential moments take care of both unbounded tails. The
cover cardinality is independent of sample size. This is the exponential
closed-set upper bound; it makes no exposed-point assumption. Open-set
lower bounds require a separate change of measure.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- A finite tilt certificate exists even when the closed set is unbounded. -/
theorem cramer_closed_cover (F : Set ℝ) (hf : IsClosed F) (Λ : ℝ → ℝ)
    (D : Set ℝ) (r : ℝ) {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (dp : p ∈ D) (dm : m ∈ D)
    (h : ∀ x ∈ F, ∃ t ∈ D, r < t * x - Λ t) :
    ∃ s : Finset D, ∀ x ∈ F, ∃ t ∈ s, r < t.val * x - Λ t.val := by
  sorry

/-- Uniform finite-sample exponential upper bound with the Legendre dual
expressed through strict lower tests, avoiding any finite-rate assumption. -/
theorem cramer_closed_set_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (Y : Ω → ℝ) (hy : ∀ i, IdentDistrib (X i) Y μ μ)
    (F : Set ℝ) (hf : IsClosed F) (r : ℝ) (hr : 0 ≤ r)
    {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (dp : Integrable (fun w => Real.exp (p * Y w)) μ)
    (dm : Integrable (fun w => Real.exp (m * Y w)) μ)
    (h : ∀ x ∈ F, ∃ t : ℝ, Integrable (fun w => Real.exp (t * Y w)) μ ∧
      r < t * x - cgf Y μ t) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      μ.real {w | (∑ i ∈ Finset.range n, X i w) / (n : ℝ) ∈ F} ≤
        C * Real.exp (-(n : ℝ) * r) := by
  sorry

end Coelestis.Nonequilibrium
