import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# FL-06 · Drag from the classical Stokes sphere profiles

For a no-slip sphere of radius a in an incident stream of speed U, use the
classical exterior tangential velocity profile and the surface pressure excess
relative to infinity. The radial normal viscous stress vanishes at the surface
in this solution, and its tangential shear is μ times the radial derivative of
the tangential velocity. The axial traction is integrated in polar coordinates
after azimuthal integration. The calculation derives the velocity derivative
and force, using these profiles and surface stress reduction as inputs. It does
not derive the exterior Stokes solution or prove its uniqueness.
-/

namespace Coelestis.ContinuumMechanics

open scoped Real Interval

/-- Tangential velocity component in spherical polar coordinates, extended as
the same expression near the surface for taking a radial derivative. -/
noncomputable def stokesTangentialVelocity (a U θ r : ℝ) : ℝ :=
  -U * Real.sin θ * (1 - (3 / 4) * (a / r) - (1 / 4) * (a / r) ^ 3)

/-- Axial component of surface traction, using pressure excess and tangential
surface shear. The polar angle is measured from the incident stream axis. -/
noncomputable def stokesAxialTraction (a μ U θ : ℝ) : ℝ :=
  -(-(3 * μ * U / (2 * a)) * Real.cos θ) * Real.cos θ -
    μ * deriv (stokesTangentialVelocity a U θ) a * Real.sin θ

/-- Integrating the classical Stokes surface stress gives axial drag 6πμaU. -/
theorem stokes_sphere_axial_drag {a : ℝ} (ha : 0 < a) (μ U : ℝ) :
    2 * π * a ^ 2 * (∫ θ in 0..π, stokesAxialTraction a μ U θ * Real.sin θ) =
      6 * π * μ * a * U := by
  have hratio : HasDerivAt (fun r : ℝ => a / r) (-(a / a ^ 2)) a := by
    convert ((hasDerivAt_id a).inv ha.ne').const_mul a using 1 <;>
      simp [div_eq_mul_inv]
  have hvel (θ : ℝ) :
      HasDerivAt (stokesTangentialVelocity a U θ) (-(3 * U * Real.sin θ / (2 * a))) a := by
    have h := (((hasDerivAt_const a (1 : ℝ)).sub (hratio.const_mul (3 / 4))).sub
      ((hratio.pow 3).const_mul (1 / 4))).const_mul (-U * Real.sin θ)
    convert h using 1
    · rfl
    · norm_num [ha.ne']
      field_simp
      ring
  have htraction (θ : ℝ) : stokesAxialTraction a μ U θ = 3 * μ * U / (2 * a) := by
    rw [stokesAxialTraction, (hvel θ).deriv]
    calc
      _ = (3 * μ * U / (2 * a)) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  simp_rw [htraction]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  field_simp
  ring

end Coelestis.ContinuumMechanics
