import Mathlib

/-!
# NE-16 · Stationary orthogonal-increment variance rate

The sum of centered pairwise orthogonal increments in a real L²
space has variance equal to the sum of their variances. With
a common increment variance this is exactly linear in time.
Adding a uniformly L²-bounded corrector preserves the rate.
This is the Hilbert-space step after a martingale decomposition;
construction of the jump-process increments remains separate.

## NE-16 · A bounded boundary corrector leaves the variance rate unchanged

Represent centered square-integrable random variables by their L²
vectors. At time n, a current differs from its centered martingale by
a boundary corrector of uniformly bounded L² norm. The reverse triangle
inequality bounds the difference of their scaled standard deviations
by C/√n, which vanishes. Squaring proves equality of long-time variance
rates. Identifying the corrected current as a martingale and computing
its predictable bracket for a specific jump process are separate.
-/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology RealInnerProductSpace InnerProductSpace

namespace Coelestis.Nonequilibrium

theorem current_variance_boundary_limit {E : Type*} [NormedAddCommGroup E]
    (M R : ℕ → E) (C σ : ℝ) (hC : ∀ n, ‖R n‖ ≤ C)
    (hM : Tendsto (fun n => ‖M n‖ / Real.sqrt (n : ℝ)) atTop (𝓝 σ)) :
    Tendsto (fun n => ‖M n + R n‖ ^ 2 / (n : ℝ)) atTop (𝓝 (σ ^ 2)) := by
  sorry

theorem current_orthogonal_variance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ → E) (v : ℝ) (ho : ∀ i j : ℕ, i < j → ⟪D i, D j⟫_ℝ = 0)
    (hv : ∀ j, ‖D j‖ ^ 2 = v) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, D j‖ ^ 2 = (n : ℝ) * v := by
  sorry

theorem current_corrected_orthogonal_variance_rate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D R : ℕ → E) (v C : ℝ) (ho : ∀ i j : ℕ, i < j → ⟪D i, D j⟫_ℝ = 0)
    (hv : ∀ j, ‖D j‖ ^ 2 = v) (hC : ∀ n, ‖R n‖ ≤ C) :
    Tendsto (fun n : ℕ => ‖(∑ j ∈ Finset.range n, D j) + R n‖ ^ 2 / (n : ℝ))
      atTop (𝓝 v) := by
  sorry

end Coelestis.Nonequilibrium
