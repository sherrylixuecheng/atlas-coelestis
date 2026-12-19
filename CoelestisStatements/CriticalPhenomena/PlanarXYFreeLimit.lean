import CoelestisStatements.CriticalPhenomena.PlanarXYBondComparison
import CoelestisStatements.CriticalPhenomena.PlanarXYLimit
import CoelestisStatements.CriticalPhenomena.PlanarXYZeroCoupling

/-!
# CP-22 · Free square-box XY limit

Push the uniform one-turn reference law to Haar measure. Projecting a
larger torus onto an inner square preserves that probability, so its
uncoupled exterior cancels exactly. The two free-box energies on the
common torus differ only by nonnegative bond increments. Comparison
therefore gives eventual monotonicity and full convergence for each pair.
No assertion about the critical inverse temperature is used or proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace Coelestis.CriticalPhenomena
namespace FreeXY

/-- Increasing the free square preserves or increases every correlation of
two sites already inside the smaller box at nonnegative inverse temperature. -/
theorem planarXY_box_beta_mono {n N : ℕ} (hn : n ≤ N) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N γ x y := by
  sorry

/-- Box growth at fixed coupling. -/
theorem planarXY_box_mono {n N : ℕ} (hn : n ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N β x y := by
  sorry

/-- The entire free-box sequence converges at each nonnegative β. -/
theorem planarXY_free_limit {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 r) := by
  sorry

/-- The canonical infinite-volume value for nonnegative inverse temperatures. -/
noncomputable def freeCorrelation (β : ℝ) (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop (fun n => planarXYCorrelation n β x y)

theorem freeCorrelation_tendsto {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (freeCorrelation β x y)) := by
  sorry

/-- Passing the two monotonicity and positivity bounds to infinite volume. -/
theorem freeCorrelation_bounds {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ) (x y : ℤ × ℤ) :
    0 ≤ freeCorrelation β x y ∧ freeCorrelation β x y ≤ freeCorrelation γ x y ∧
      freeCorrelation γ x y ≤ 1 := by
  sorry

end FreeXY
end Coelestis.CriticalPhenomena
