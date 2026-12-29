import CoelestisStatements.Elasticity.KelvinSurfaceMoment

/-!
# EA-21 · Kelvin traction against tests on Euclidean spheres

For the Kelvin displacement in three-dimensional isotropic elasticity, integrate the
outward Lamé traction against a continuous scalar test on a sphere of radius r.
The surface measure is the pushforward of r² times the Euclidean angular measure
under n ↦ r • n. Assume μ > 0, ν < 1/2, and (1 − 2ν) λ = 2μν.

The radius factor cancels the r⁻² traction scaling. The exact resultant gives the
constant-test contribution −Fᵢ φ(0). Bounding the centered test on the sphere gives
a linear error in r for tests Lipschitz at the origin. Continuity alone gives the
right-sided limit. The distributional Navier equation requires a separate bulk
integration by parts on the punctured domain.
-/

set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

/-- Component i of the outward Kelvin traction on the radius-r sphere, weighted by φ. -/
noncomputable def kelvinWeightedSurfaceFlux (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (φ : E₃ → ℝ) (i : Fin 3) : ℝ :=
  ∫ n : S₂, (r ^ 2 * kelvinSphereTraction μ lam ν r F (fun j => n.val j) i) *
    φ (r • n.val) ∂ω₂

/-- Subtracting the pole contribution is equivalent to centering the test at the pole. -/
theorem kelvin_weighted_surface_flux_centered (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    kelvinWeightedSurfaceFlux μ lam ν r F φ i - (-F i * φ 0) =
      kelvinWeightedSurfaceFlux μ lam ν r F (fun x => φ x - φ 0) i := by
  sorry

/-- An anchored Lipschitz bound on the radius-r ball yields an explicit linear flux error. -/
theorem kelvin_weighted_surface_flux_error (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x, ‖x‖ ≤ r → |φ x - φ 0| ≤ L * ‖x‖) (i : Fin 3) :
    |kelvinWeightedSurfaceFlux μ lam ν r F φ i - (-F i * φ 0)| ≤
      (|4 * ν - 2| * |F i| + 6 * ∑ j, |F j|) / (4 * (1 - ν)) * (L * r) := by
  sorry

/-- The outward Kelvin traction tested on Euclidean spheres converges to −Fᵢ φ(0). -/
theorem kelvin_weighted_surface_flux_tendsto (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    Tendsto (fun r => kelvinWeightedSurfaceFlux μ lam ν r F φ i)
      (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
  sorry

end Coelestis.Elasticity
