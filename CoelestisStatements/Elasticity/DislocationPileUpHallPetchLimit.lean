import CoelestisStatements.Elasticity.DislocationPileUpExtentLimit

/-!
# EA-13 · Hall–Petch asymptotic at actual discrete threshold extents

For the single-slip ordered pile-up with N=n+1 mobile dislocations and a
pinned leader, positive pair coefficient A, and a prescribed positive
critical leading stress τ★, set the applied drive to τ★/(N+1). The
pinned-leader force theorem counts all N+1 dislocations and gives the
critical leading stress exactly. Let d_N be the actual distance from the
pin to the last mobile dislocation at this threshold. Then d_N tends to
infinity and τ_N √d_N tends to √(2Aτ★).

Rescaling positions by τ_N/A gives the unit-coefficient equilibrium.
Its sharp extent-per-mobile-count limit supplies the dimensional Hall–Petch
coefficient. The result concerns resolved shear along the actual discrete
threshold sequence. The leading-stress criterion is a model assumption.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The applied drive giving critical leading stress for n+1 mobile sites
and one pinned leader. -/
noncomputable def discretePileUpThresholdDrive (τstar : ℝ) (n : ℕ) : ℝ :=
  τstar / ((n : ℝ) + 1 + 1)

/-- The single-slip Hall–Petch asymptotic along the actual finite threshold
equilibria. -/
theorem discretePileUp_hallPetch_threshold_limit (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τstar : ℝ) (hA : 0 < A) (hτstar : 0 < τstar)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 →
      discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) i = 0) :
    (∀ n, discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) 0 = τstar) ∧
      Tendsto (fun n => discretePileUpExtent (x n)) atTop atTop ∧
      Tendsto (fun n => discretePileUpThresholdDrive τstar n * √(discretePileUpExtent (x n)))
        atTop (𝓝 (√(2 * A * τstar))) := by
  sorry

end Coelestis.Elasticity
