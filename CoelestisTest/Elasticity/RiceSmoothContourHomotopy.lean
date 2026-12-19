import Coelestis.Elasticity.RiceSmoothContourHomotopy

/-! # Degenerate zero-current flux and the horizontal flux convention. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example (x tangent : ℝ × ℝ) : riceNormalFluxDensity (fun _ => 0) (fun _ => 0) x tangent = 0 := by
  simp [riceNormalFluxDensity]

example (x : ℝ × ℝ) : riceNormalFluxDensity (fun _ => 1) (fun _ => 0) x (0, 1) = 1 := by
  norm_num [riceNormalFluxDensity]

end Coelestis.Elasticity
