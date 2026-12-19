import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Filter

/-!
# NE-21 · Pawula's truncation theorem for scalar transition moments

At a fixed starting state, the increment laws are nonnegative probability
measures on the real line, with integrable powers. Assume the time-normalized
moments have finite right limits. Cauchy–Schwarz yields an inequality on these
limits, which propagates each nonzero order above two to arbitrarily high
orders. The missing factorial normalization does not change which coefficients
vanish. The statement concerns the coefficients of a formal expansion.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Nonequilibrium

/-- Time-normalized moment of a scalar increment law. -/
noncomputable def pawulaMoment (μ : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (∫ x, x ^ n ∂μ t) / t

/-- One Cauchy–Schwarz inequality survives the small-time limit. -/
theorem pawula_moment_limit_sq_le (μ : ℝ → Measure ℝ) (c : ℕ → ℝ)
    (hIntegrable : ∀ t > 0, ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (μ t))
    (hLimit : ∀ n ≥ 1, Tendsto (pawulaMoment μ n) (𝓝[>] 0) (𝓝 (c n)))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    c (a + b) ^ 2 ≤ c (2 * a) * c (2 * b) := by
  sorry

/-- Any nonzero order above two forces nonzero orders at arbitrarily
large indices. In particular an eventually zero expansion stops by order two. -/
theorem pawula_truncation (μ : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)] (c : ℕ → ℝ)
    (hIntegrable : ∀ t > 0, ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (μ t))
    (hLimit : ∀ n ≥ 1, Tendsto (pawulaMoment μ n) (𝓝[>] 0) (𝓝 (c n))) :
    (∀ n ≥ 3, c n = 0) ∨ (∀ N : ℕ, ∃ n ≥ N, c n ≠ 0) := by
  sorry

end Coelestis.Nonequilibrium
