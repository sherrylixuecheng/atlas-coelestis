import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Long-time discrete Einstein–Green–Kubo relation (NE-31)

For stationary sampled velocities with time step dt, assume the ensemble MSD and
the lag VACF satisfy the triangular summation identity. Absolute summability of the
VACF justifies passing the limit through the triangular weights, which are bounded by
one and tend to one at each positive lag. The three-dimensional Einstein normalization
then yields the discrete Green–Kubo sum. The fixed periodic-record identity and statistical
convergence of estimators from sampled trajectories concern different hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset
open scoped Topology

/-- An absolutely summable discrete VACF gives the long-time three-dimensional Einstein limit. -/
theorem discrete_green_kubo_einstein_limit (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hSummable : Summable (fun k => ‖C k‖))
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop
      (𝓝 (dt / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0))) := by
  sorry

end Coelestis.Nonequilibrium
