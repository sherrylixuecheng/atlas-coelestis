import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-!
# Discrete Einstein-Green-Kubo limit as a Cesaro sum (NE-11, NE-31)

Theory: for sampled stationary velocities the mean-square displacement is a triangular sum
of the velocity autocorrelation, and its long-time slope is the diffusivity.
Setting: velocities are vectors in a real inner product space (for example square-integrable
random vectors), so the ensemble average of a product is the inner product.
Proved: stationarity implies the triangular identity; under that identity the Einstein limit
exists exactly when the partial sums of the autocorrelation converge in the Cesaro sense;
ordinary convergence of the partial sums is enough; two counterexamples to dropping
absolute summability in NE-31.1.
Proof sketch: exchange the order of the triangular double sum, then use the Cesaro mean.
Not covered: convergence of estimators from finite trajectories, continuous time.
Catalogue ids: NE-11, NE-31. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset

open scoped Topology RealInnerProductSpace

/-- Sum of the autocorrelation over the positive lags `1, ..., j`. -/
def lagPartialSum (C : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Ico 1 (j + 1), C k

/-- The triangular sum is the sum of the first `n` lag partial sums. -/
theorem triangular_sum_eq_partialSums (C : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k = ∑ j ∈ range n, lagPartialSum C j := by
  sorry

/-- Stationary second moments give the triangular mean-square displacement identity. -/
theorem stationary_displacement_msd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (C : ℕ → ℝ) (dt : ℝ)
    (hStationary : ∀ i k : ℕ, ⟪v i, v (i + k)⟫ = C k) (n : ℕ) :
    ‖dt • ∑ i ∈ range n, v i‖ ^ 2 =
      dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
  sorry

/-- The Einstein limit exists with a given value exactly when the lag partial sums have the
corresponding Cesaro limit. No summability is assumed. -/
theorem green_kubo_limit_iff_cesaro (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) (s : ℝ) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) ↔
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, lagPartialSum C j) atTop (𝓝 s) := by
  sorry

/-- Convergence of the lag partial sums, possibly conditional, gives the Einstein limit. -/
theorem green_kubo_limit_of_convergent (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) {s : ℝ}
    (hPartial : Tendsto (lagPartialSum C) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) := by
  sorry

/-- Constant autocorrelation (ballistic motion): the triangular identity holds and the
Einstein ratio has no finite limit. -/
theorem green_kubo_constant_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      ¬ Summable (fun k => ‖C k‖) ∧
      ∀ D : ℝ, ¬ Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 D) := by
  sorry

/-- Alternating autocorrelation: the Einstein ratio converges to zero, while the formula of
NE-31.1 read with the unconditional sum (zero for a nonsummable family) gives `1/6`. -/
theorem green_kubo_alternating_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 0) ∧
      (1 : ℝ) / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0) = 1 / 6 := by
  sorry

end Coelestis.Nonequilibrium
