import CoelestisStatements.Elasticity.DislocationPileUpCatalanMoments
import CoelestisStatements.Elasticity.PileUpHilbertTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EA-13 · Matching discrete pile-up moments to the continuum profile

The normalized continuum profile is √((4−x)/x)/(2π) on (0,4). Its mass is
one and its k-th moment is the k-th Catalan number. The endpoint barrier
x^k(4−x)√x√(4−x) vanishes at both ends, and integration of its derivative
gives the exact moment recurrence. The same Catalan numbers already
describe the limiting moments of the finite normalized reciprocal-force
equilibria.

Consequently every real polynomial test on the actual normalized mobile
positions converges to its integral against the continuum profile.
The statement covers polynomial tests.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Polynomial
open scoped Topology Interval

namespace Coelestis.Elasticity

/-- The normalized continuum profile has the Catalan moments. -/
theorem pileUp_continuum_moment_catalan (k : ℕ) :
    (1 / (2 * Real.pi)) * (∫ x in Ioo (0 : ℝ) 4, x ^ k * pileUpDensity 4 x) =
      (catalan k : ℝ) := by
  sorry

/-- For each real polynomial, the empirical test of the actual normalized
finite equilibria tends to the corresponding continuum profile integral. -/
theorem discretePileUp_polynomial_test_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (P : ℝ[X]) :
    Tendsto (fun n => (∑ i : Fin (n + 1), P.eval (pileUpNormalizedPosition (x n) A τ i)) /
        ((n : ℝ) + 1)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ u in Ioo (0 : ℝ) 4, P.eval u * pileUpDensity 4 u)) := by
  sorry

end Coelestis.Elasticity
