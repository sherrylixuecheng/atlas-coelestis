import CoelestisStatements.Elasticity.DislocationPileUpLaguerre
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# EA-13 · Catalan limits of the normalized finite pile-up moments

Use the actual discrete straight-slip-line equilibrium with positive
interaction A and applied stress τ. For n+1 mobile sites the dimensionless
position is 2τ(xᵢ−x₀)/(A(n+1)). Its empirical order-k moment averages the
k-th power across the mobile sites. Moment zero is one. After
symmetrizing the reciprocal force law and subtracting the diagonal
terms of the divided power, there is an exact convolution recurrence
with a correction proportional to 1/(n+1). For every fixed order the
moments converge to the corresponding Catalan number as the count grows.

The theorem concerns the actual finite equilibria, whose existence and
uniqueness are established separately. Identification of weak convergence
to the continuum density is outside this statement.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The scaled mobile coordinate divided by the positive number of mobile sites. -/
noncomputable def pileUpNormalizedPosition {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  pileUpScaledPosition x A τ i / ((n : ℝ) + 1)

/-- The normalized empirical moment of the finite mobile positions. -/
noncomputable def pileUpEmpiricalMoment {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ : ℝ) (k : ℕ) : ℝ :=
  (∑ i : Fin (n + 1), (pileUpNormalizedPosition x A τ i) ^ k) / ((n : ℝ) + 1)

/-- The normalized empirical measure has unit mass at every index. -/
theorem discretePileUp_moment_zero {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ) :
    pileUpEmpiricalMoment x A τ 0 = 1 := by
  sorry

/-- Exact moment convolution and inverse-count correction of the finite
reciprocal equilibrium. -/
theorem discretePileUp_moment_recurrence {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ) (k : ℕ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    pileUpEmpiricalMoment x A τ (k + 1) =
      (∑ r : Fin (k + 1), pileUpEmpiricalMoment x A τ r *
        pileUpEmpiricalMoment x A τ (k - r)) +
      (1 - (k : ℝ)) * pileUpEmpiricalMoment x A τ k / ((n : ℝ) + 1) := by
  sorry

/-- Every fixed empirical moment converges to its Catalan value on the
family of actual finite glide equilibria. -/
theorem discretePileUp_moments_tendsto_catalan (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (k : ℕ) :
    Tendsto (fun n => pileUpEmpiricalMoment (x n) A τ k) atTop (𝓝 (catalan k : ℝ)) := by
  sorry

end Coelestis.Elasticity
