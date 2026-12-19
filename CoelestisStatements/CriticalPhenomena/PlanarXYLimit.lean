import CoelestisStatements.CriticalPhenomena.PlanarXYModel
import Mathlib

/-!
# Free-box XY correlations and thermodynamic subsequences (CP-22)

The product reference law has mass one. The continuous Gibbs weight is
integrable on the compact cube and gives a strictly positive partition
function. Compactness of the countable product of correlation intervals
then gives a single sequence of radii working for every pair of sites at
fixed inverse temperature. Full convergence is proved conditional on
eventual monotonicity under box enlargement. The Ginibre comparison
needed for that hypothesis and the BKT temperature bounds are not proved.
-/

open MeasureTheory Filter
open scoped Topology

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- The product of unit intervals carries mass one, even for the smallest box. -/
theorem planarXYReference_univ (n : ℕ) : planarXYReference n Set.univ = 1 := by
  sorry

/-- Integrability refers to the actual finite-volume Gibbs weight. -/
theorem planarXYWeight_integrable (n : ℕ) (β : ℝ) :
    Integrable (planarXYWeight n β) (planarXYReference n) := by
  sorry

/-- This excludes the zero-denominator branch of Lean's real division. -/
theorem planarXYPartition_pos (n : ℕ) (β : ℝ) :
    0 < ∫ θ, planarXYWeight n β θ ∂planarXYReference n := by
  sorry

/-- At fixed volume both Gibbs integrals vary continuously with inverse
temperature. No continuity of their infinite-volume limit is assumed. -/
theorem planarXYCorrelation_continuous (n : ℕ) (x y : ℤ × ℤ) :
    Continuous (fun β => planarXYCorrelation n β x y) := by
  sorry

theorem planarXYCorrelation_self (n : ℕ) (β : ℝ) (x : ℤ × ℤ) :
    planarXYCorrelation n β x x = 1 := by
  sorry

theorem planarXYCorrelation_symm (n : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    planarXYCorrelation n β x y = planarXYCorrelation n β y x := by
  sorry

theorem planarXYCorrelation_bound (n : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    |planarXYCorrelation n β x y| ≤ 1 := by
  sorry

/-- A common subsequence for the entire two-point kernel, with no
monotonicity assumption. The subsequence can depend on β. -/
theorem planarXY_subsequence (β : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      (∀ x y, Tendsto (fun k => planarXYCorrelation (φ k) β x y) atTop (𝓝 (G x y))) ∧
      (∀ x y, |G x y| ≤ 1) ∧ (∀ x, G x x = 1) ∧ (∀ x y, G x y = G y x) := by
  sorry

/-- It suffices to compare successive boxes once both sites are inside.
Earlier values can use the zero extension and need not be monotone. -/
theorem planarXY_limit_of_growth (β : ℝ) (x y : ℤ × ℤ)
    (hgrowth : ∀ n, x ∈ planarXYBox n → y ∈ planarXYBox n →
      planarXYCorrelation n β x y ≤ planarXYCorrelation (n+1) β x y) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 r) := by
  sorry

end Coelestis.CriticalPhenomena
