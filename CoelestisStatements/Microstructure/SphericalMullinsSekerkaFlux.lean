import Mathlib

/-!
# MK-12 · Exterior radial Mullins–Sekerka problem

The radially symmetric quasistatic diffusion equation is in divergence form
`(r² u')' = 0`. With Gibbs–Thomson value `2Γ/R` at the sphere and
driving concentration `Δ` at infinity, the solution is unique and has a
Coulomb tail. Its derivative and Stefan velocity supply the background
for the shape analysis. Nonspherical curvature linearization is a separate step.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- The unique radial field with prescribed radius and far-field values. -/
theorem mullinsSekerka_radial_solution
    (u : ℝ → ℝ) (R Γ Δ : ℝ) (hR : 0 < R)
    (hu : Differentiable ℝ u)
    (hLap : ∀ r > R, HasDerivAt (fun x => x ^ 2 * deriv u x) 0 r)
    (hBoundary : u R = 2 * Γ / R)
    (hFar : Tendsto u atTop (𝓝 Δ)) :
    ∀ r ≥ R, u r = Δ + (2 * Γ / R - Δ) * R / r := by
  sorry

/-- Boundary gradient of the radial Dirichlet profile used in the Stefan law. -/
theorem mullinsSekerka_radial_boundary_derivative (R Γ Δ : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => Δ + (2 * Γ / R - Δ) * R / r)
      ((Δ - 2 * Γ / R) / R) R := by
  sorry

end Coelestis.Microstructure
