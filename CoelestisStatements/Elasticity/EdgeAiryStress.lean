import Mathlib

/-!
# EA-20 · Stress from the polar Airy function

For an edge dislocation with x-directed Burgers vector take the supplied
Airy potential −C r log(r) sin(θ). Differentiate in polar coordinates
off the core to recover all three stress components used in EA-37.
Deriving this potential from the displacement jump is outside the claim.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity
open Filter
open scoped Topology

noncomputable def edgeAiry (C r θ : ℝ) := -C * (r * Real.log r) * Real.sin θ

theorem edgeAiry_radial (C r θ : ℝ) (hr : 0 < r) :
    deriv (fun s => edgeAiry C s θ) r = -C * (Real.log r + 1) * Real.sin θ := by
  sorry

theorem edgeAiry_angular (C r θ : ℝ) :
    deriv (edgeAiry C r) θ = -C * (r * Real.log r) * Real.cos θ := by
  sorry

/-- The polar Airy operator in the order rr, θθ, rθ. -/
theorem edgeAiry_stress (C r θ : ℝ) (hr : 0 < r) :
    deriv (fun s => edgeAiry C s θ) r / r + deriv (deriv (edgeAiry C r)) θ / r ^ 2 =
      -C * Real.sin θ / r ∧
    deriv (deriv (fun s => edgeAiry C s θ)) r = -C * Real.sin θ / r ∧
    -deriv (fun s => deriv (edgeAiry C s) θ / s) r = C * Real.cos θ / r := by
  sorry

end Coelestis.Elasticity
