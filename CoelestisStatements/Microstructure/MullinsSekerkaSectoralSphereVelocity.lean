import CoelestisStatements.Microstructure.MullinsSekerkaSectoralPolarResidual

/-!
# MK-12 · Sectoral normal-velocity first variation on the reference sphere

For the one-sided quasistatic sectoral calculation of Mullins and
Sekerka (1963), `mullins1963morphological`, doi:10.1063/1.1702607,
pull back the ambient harmonic polynomial to the actual outward
orthonormal radial chart at each reference point. The sphere's
exterior field is the radial base plus the same equator-normalized
decaying disturbance already used for the Gibbs–Thomson calculation.

The angular gradient tilt contributes zero to the first variation
of the physical normal velocity. The derivative at every reference
point is the local sectoral height times the same mode exponent.
The reference radius is frozen and the result is pointwise first
order in the shape parameter.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set Matrix
open scoped Topology Matrix

namespace Coelestis.Microstructure

/-- Pull back the ambient sectoral polynomial to the rotated radial chart.
The planar coordinates remain defined at the poles. -/
noncomputable def mullinsSekerkaSectoralSphereChart (m : ℕ) (a b x y : ℝ) : ℝ :=
  let ρ := Real.sqrt (1 - a ^ 2)
  let z := Real.sqrt (1 - x ^ 2 - y ^ 2)
  let X := ρ * z + a * x
  mullinsSekerkaSectoralCartesian m
    (X * Real.cos b - y * Real.sin b) (X * Real.sin b + y * Real.cos b)

/-- The physical exterior normal velocity in the rotated chart, with the
equatorial disturbance multiplied by the actual angular profile. -/
noncomputable def mullinsSekerkaSectoralSphereNormalVelocity
    (m : ℕ) (Δ Γ R M a b : ℝ) (e : ℝ) : ℝ :=
  let H := mullinsSekerkaSectoralSphereChart m a b
  let base := mullinsSekerkaRadialField Δ Γ R
  let u := fun e r x y =>
    base r + (mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 - base r) * H x y
  mullinsSekerkaMovingExteriorVelocity R M H u e

/-- At every point of the reference sphere the exterior normal-velocity
variation is the sectoral height times the common mode exponent. -/
theorem mullinsSekerka_sectoral_sphere_normal_velocity_deriv
    (m : ℕ) (Δ Γ R M a b : ℝ) (hm : 0 < m) (hR : 0 < R) (ha : 0 ≤ 1 - a ^ 2) :
    HasDerivAt (mullinsSekerkaSectoralSphereNormalVelocity m Δ Γ R M a b)
      (mullinsSekerkaSectoral m a b * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
