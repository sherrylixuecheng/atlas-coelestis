import CoelestisStatements.Elasticity.DislocationPileUpContinuumMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# EA-13 · Bounded continuous tests of the continuum pile-up limit

For the actual strictly ordered reciprocal-force equilibria with n+1
mobile sites, positive A and τ, and normalized positions
2τ(xᵢ−x₀)/(A(n+1)), the empirical average of every bounded continuous
real scalar test tends to its integral against √((4−u)/u)/(2π) on (0,4).

Choose a polynomial approximating the test uniformly on [0,5].
Polynomial-test convergence is already established. The high Catalan
moment bounds control the contribution beyond 5 without assuming a
uniform support bound on the finite dislocation positions.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Polynomial
open scoped Topology

namespace Coelestis.Elasticity

/-- The empirical average of a test over the normalized mobile sites. -/
noncomputable def pileUpEmpiricalTest {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (n + 1), f (pileUpNormalizedPosition x A τ i)) / ((n : ℝ) + 1)

/-- The test integral against the unit-mass continuum pile-up profile. -/
noncomputable def pileUpContinuumTest (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u in Ioo (0 : ℝ) 4, f u * pileUpDensity 4 u

/-- Every bounded continuous scalar test has the continuum pile-up limit. -/
theorem discretePileUp_bounded_continuous_test_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hbounded : ∀ u : ℝ, |f u| ≤ M) :
    Tendsto (fun n => pileUpEmpiricalTest (x n) A τ f) atTop (𝓝 (pileUpContinuumTest f)) := by
  sorry

end Coelestis.Elasticity
