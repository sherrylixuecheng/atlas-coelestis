import CoelestisStatements.GeneralRelativity.KruskalSzekeres
import CoelestisStatements.GeneralRelativity.KillingOrbits
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# GR-22 · The normalized Schwarzschild Killing generator on the future Kruskal horizon

For positive Schwarzschild mass, the exterior time-translation field extends as
`K = (X,T,0,0)/(4M)` in the actual Kruskal metric. The exterior chart map fixes this
normalization, and the coordinate Killing equation holds on the regular chart domain.

On the right future sheet `T = X > 0`, the field is nonzero, null and normal to the sheet.
The lowered covariant-acceleration relation gives `∇_K K = (1/(4M)) K` there. The theorem
concerns this local horizon sheet away from the angular axis.

Catalogue id: GR-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Real Set

namespace Coelestis.GeneralRelativity

/-- The Schwarzschild time-translation field in Kruskal coordinates. -/
noncomputable def schwarzschildKruskalTimeKilling (M : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 1 / (4 * M), y 0 / (4 * M), 0, 0]

/-- The actual exterior chart map sends the Schwarzschild time-coordinate vector to the
normalized Kruskal boost. -/
theorem schwarzschild_time_translation_kruskal_exterior {M : ℝ} (hM : 0 < M)
    {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) :
    kruskalExt M y ∈ kruskalRight ∧
    HasDerivAt (fun t : ℝ => kruskalExt M ![t, y 1, y 2, y 3])
      (schwarzschildKruskalTimeKilling M (kruskalExt M y)) (y 0) := by
  sorry

/-- The normalized boost satisfies the coordinate Killing equation of the actual Kruskal metric. -/
theorem schwarzschild_kruskal_time_killing {M : ℝ} (hM : 0 < M) {y : Fin 4 → ℝ}
    (hy : y ∈ kruskalDomain) :
    IsCoordKillingAt (kruskalMetric M) (schwarzschildKruskalTimeKilling M) y := by
  sorry

/-- On the right future sheet, the actual normalized Killing field is a nonzero null normal
with nonaffinity `1/(4M)`. The final statement is the lowered form of its covariant
acceleration equation. -/
theorem schwarzschild_kruskal_future_horizon_nonaffinity {M : ℝ} (hM : 0 < M)
    {y : Fin 4 → ℝ} (hy : y ∈ kruskalDomain) (hSheet : y 0 = y 1) (hFuture : 0 < y 0) :
    let K := schwarzschildKruskalTimeKilling M y
    kruskalR M (y 1 ^ 2 - y 0 ^ 2) = 2 * M ∧ K ≠ 0 ∧ K 0 = K 1 ∧
    (∀ z : Fin 4 → ℝ, z 0 = z 1 →
      ∑ i, ∑ j, kruskalMetric M y i j * K i * z j = 0) ∧
    IsLoweredGeodesicAt (kruskalMetric M) y K
      (fun i => fderiv ℝ (fun x => schwarzschildKruskalTimeKilling M x i) y K -
        (1 / (4 * M)) * K i) := by
  sorry

end Coelestis.GeneralRelativity
