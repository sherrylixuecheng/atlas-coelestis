import Coelestis.Elasticity.KelvinWeightedSurfaceTraction

/-!
# EA-21 · Radial test for the Kelvin weighted traction

Take μ = 1, λ = ν = 0, a force with every component equal to one, and the
nonconstant scalar test φ(x) = 1 + ‖x‖. On a sphere φ is constant with
value 1 + r, so the first traction component has flux −(1 + r).
This also instantiates the Lipschitz estimate and the right-sided limit.
-/

set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "φ" => (fun x : E₃ => 1 + ‖x‖)

example (r : ℝ) (hr : 0 < r) :
    kelvinWeightedSurfaceFlux 1 0 0 r (fun _ => 1) φ 0 = -(1 + r) := by
  have hnorm (n : sphere (0 : E₃) 1) : ‖r • n.val‖ = r := by
    have hunit : ‖n.val‖ = 1 := by
      have hn := n.property
      simp only [mem_sphere, dist_zero_right] at hn
      exact hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunit, mul_one]
  simp only [kelvinWeightedSurfaceFlux, hnorm, integral_mul_const, integral_const_mul]
  have h := kelvin_surface_traction_resultant 1 0 0 r (fun _ => 1)
    one_pos (by norm_num) hr (by norm_num) 0
  change r ^ 2 * _ = -(1 : ℝ) at h
  rw [h]
  ring

example (r : ℝ) (hr : 0 < r) :
    |kelvinWeightedSurfaceFlux 1 0 0 r (fun _ => 1) φ 0 - (-1)| ≤ 5 * r := by
  have hLip (x : E₃) : |φ x - φ 0| ≤ (1 : ℝ) * ‖x‖ := by
    simp [abs_of_nonneg (norm_nonneg x)]
  have h := kelvin_weighted_surface_flux_error 1 0 0 r (fun _ => 1)
    one_pos (by norm_num) hr (by norm_num) φ (continuous_const.add continuous_norm)
    1 zero_le_one (fun x _ => hLip x) 0
  norm_num [Fin.sum_univ_three] at h
  exact h

example : Tendsto (fun r => kelvinWeightedSurfaceFlux 1 0 0 r (fun _ => 1) φ 0)
    (𝓝[>] 0) (𝓝 (-1)) := by
  simpa using kelvin_weighted_surface_flux_tendsto 1 0 0 (fun _ => 1)
    one_pos (by norm_num) (by norm_num) φ (continuous_const.add continuous_norm) 0

end Coelestis.Elasticity
