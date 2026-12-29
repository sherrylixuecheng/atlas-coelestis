import CoelestisStatements.Elasticity.DislocationPileUpWeakContinuum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-13 · Sharp finite pile-up extent and asymptotic dimensional count

For the actual strictly ordered reciprocal-force equilibria with positive
A and τ and N=n+1 mobile sites, every normalized position is at most
4(1+1/N). The bound follows from the finite moment recurrence at all
orders. Bounded continuous tests of the continuum profile show that
the last mobile site eventually exceeds each strict lower threshold
below 4, so its normalized position tends to 4.

In the full ordering the last mobile site is Fin.last (n+1), and the
extent is its distance to the pin. The extent per mobile count tends to
2A/τ and the reciprocal count per extent tends to τ/(2A).
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The dimensional distance from the pin to the last mobile dislocation. -/
noncomputable def discretePileUpExtent {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  x (Fin.last (n + 1)) - x 0

/-- A finite upper bound for every normalized mobile position. -/
theorem discretePileUp_normalized_site_le {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0)
    (i : Fin (n + 1)) :
    pileUpNormalizedPosition x A τ i ≤ 4 * (1 + 1 / ((n : ℝ) + 1)) := by
  sorry

/-- The true normalized last site of the finite equilibrium converges to
the right endpoint of the continuum profile. -/
theorem discretePileUp_last_site_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n => pileUpNormalizedPosition (x n) A τ (Fin.last n)) atTop (𝓝 4) := by
  sorry

/-- Dimensional extent per mobile site and its inverse for the same
actual family of ordered glide equilibria. -/
theorem discretePileUp_extent_count_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n : ℕ => discretePileUpExtent (x n) / ((n : ℝ) + 1)) atTop (𝓝 (2 * A / τ)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / discretePileUpExtent (x n)) atTop
        (𝓝 (τ / (2 * A))) := by
  sorry

end Coelestis.Elasticity
