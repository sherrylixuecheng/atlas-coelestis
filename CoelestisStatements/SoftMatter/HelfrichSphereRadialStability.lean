import CoelestisStatements.SoftMatter.HelfrichSphereRadialVariation

/-!
# Radial stability and the spherical fold (PS-20 supplement)

On the positive-radius round-sphere branch, the fixed-coefficient
Helfrich energy has a cubic radial polynomial. At a stationary radius
its exact increment factors into the squared radial displacement and
an affine term. For negative exterior-minus-interior pressure, positive
bending modulus and spontaneous curvature, and nonnegative tension,
a positive discriminant gives a local radial minimum at the smaller
stationary radius and a local radial maximum at the larger one.
At the fold the energy increment instead has an exact cubic sign change.

All comparisons are radial at fixed coefficients. The result uses the
energy conventions of the spherical radial variation and does not
establish stability against general shape perturbations.
-/

open Filter
open scoped Topology

namespace Coelestis.SoftMatter

set_option autoImplicit false

/-- The exact finite radial energy increment at a stationary sphere. -/
theorem helfrich_sphere_stationary_radial_increment (κ κG c σ p r s : ℝ)
    (hr : 0 < r) (hs : 0 < s)
    (hStat : deriv (helfrichSphereRadialEnergy κ κG c σ p) r = 0) :
    helfrichSphereRadialEnergy κ κG c σ p s - helfrichSphereRadialEnergy κ κG c σ p r =
      4 * Real.pi * (s - r) ^ 2 * (p * r + (κ * c ^ 2 + 2 * σ) / 2 + p * (s - r) / 3) := by
  sorry

/-- Under negative pressure difference, positive discriminant gives two
positive stationary radii. The smaller is a strict radial minimum and the
larger a strict radial maximum. -/
theorem helfrich_sphere_negative_pressure_radial_branches
    (κ κG c σ P : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hσ : 0 ≤ σ) (hP : 0 < P)
    (hD : 0 < (κ * c ^ 2 + 2 * σ) ^ 2 - 8 * P * κ * c) :
    let B := κ * c ^ 2 + 2 * σ
    let d := Real.sqrt (B ^ 2 - 8 * P * κ * c)
    let lo := (B - d) / (2 * P)
    let hi := (B + d) / (2 * P)
    let E := helfrichSphereRadialEnergy κ κG c σ (-P)
    0 < lo ∧ lo < hi ∧
      (∀ r : ℝ, 0 < r → (deriv E r = 0 ↔ r = lo ∨ r = hi)) ∧
      (∀ᶠ s in 𝓝 lo, s ≠ lo → E lo < E s) ∧
      (∀ᶠ s in 𝓝 hi, s ≠ hi → E s < E hi) := by
  sorry

/-- When the quadratic coefficient of the local increment vanishes, the
exact energy increment is cubic, with nonzero coefficient for nonzero
pressure difference. -/
theorem helfrich_sphere_radial_fold_increment
    (κ κG c σ p r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hStat : deriv (helfrichSphereRadialEnergy κ κG c σ p) r = 0)
    (hFold : p * r + (κ * c ^ 2 + 2 * σ) / 2 = 0) :
    helfrichSphereRadialEnergy κ κG c σ p s - helfrichSphereRadialEnergy κ κG c σ p r =
      4 * Real.pi * p / 3 * (s - r) ^ 3 := by
  sorry

end Coelestis.SoftMatter
