import CoelestisStatements.Plasma.GradShafranovLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PL-11 · A polynomial Grad–Shafranov equilibrium with closed flux levels

The flux ψ(R,Z) = a(R²−R₀²)² + bR²Z² has Grad–Shafranov operator
(8a+2b)R². It solves the scalar equation with constant toroidal profile
and a linear pressure profile of slope −(8a+2b)/μ. For positive a and b,
the map (R,Z) ↦ (R²−R₀²,RZ) turns a positive-radius flux level into the
ellipse a u²+b v²=ℓ. For ℓ<aR₀⁴ the whole ellipse lies in the range
of the map, and the inverse maps it to a compact meridional level.

This is an explicit Solov’ev-type family. The general free-boundary
equilibrium problem and regularity at the geometric axis are separate.
Catalogue id: PL-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

/-- A polynomial axisymmetric flux with constant toroidal profile. -/
def solovevFlux (a b R₀ R Z : ℝ) : ℝ :=
  a * (R ^ 2 - R₀ ^ 2) ^ 2 + b * R ^ 2 * Z ^ 2

/-- The polynomial flux operator uses the actual coordinate derivatives. -/
theorem solovev_flux_operator (a b R₀ R Z : ℝ) (hR : 0 < R) :
    gradShafranovOperator R (deriv (fun r => solovevFlux a b R₀ r Z) R)
      (deriv (deriv (fun r => solovevFlux a b R₀ r Z)) R)
      (deriv (deriv (solovevFlux a b R₀ R)) Z) = (8 * a + 2 * b) * R ^ 2 := by
  sorry

/-- The flux solves the scalar equilibrium with a constant toroidal profile and linear pressure. -/
theorem solovev_flux_scalar_equilibrium (a b R₀ R Z μ p₀ : ℝ)
    (hR : 0 < R) (hμ : 0 < μ) :
    gradShafranovOperator R (deriv (fun r => solovevFlux a b R₀ r Z) R)
      (deriv (deriv (fun r => solovevFlux a b R₀ r Z)) R)
      (deriv (deriv (solovevFlux a b R₀ R)) Z) +
      μ * R ^ 2 * (deriv (fun ψ => p₀ - (8 * a + 2 * b) / μ * ψ)
        (solovevFlux a b R₀ R Z)) = 0 := by
  sorry

/-- Coordinates in which the flux levels are literal plane ellipses. -/
def solovevEllipseCoords (R₀ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 ^ 2 - R₀ ^ 2, x.1 * x.2)

/-- Below the geometric-axis threshold, the entire ellipse corresponds to positive-radius flux points. -/
theorem solovev_flux_ellipse_bijection {a b R₀ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀) (hLevel : ℓ < a * R₀ ^ 4) :
    BijOn (solovevEllipseCoords R₀)
      {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ}
      {u : ℝ × ℝ | a * u.1 ^ 2 + b * u.2 ^ 2 = ℓ} := by
  sorry

/-- These flux levels are compact in the meridional plane. -/
theorem solovev_flux_level_compact {a b R₀ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀) (hLevel : ℓ < a * R₀ ^ 4) :
    IsCompact {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ} := by
  sorry

end Coelestis.Plasma
