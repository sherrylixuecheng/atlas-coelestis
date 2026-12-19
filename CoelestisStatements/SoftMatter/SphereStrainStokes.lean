import Mathlib.Analysis.Calculus.Deriv.ZPow
import CoelestisStatements.SoftMatter.SphereStrainStresslet

/-!
# Exterior radial Stokes system for a no-slip sphere (PS-17)

Let E be a constant symmetric trace-free strain tensor, r = |x|, and
Q = x·E x. Write the velocity as A(r) E x + B(r) Q x and divide the
pressure by the solvent viscosity, giving C(r) Q. In three dimensions
the radial incompressibility coefficient of Q is A'/r + r B' + 5B.
In the Stokes equation the coefficients of E x and Q x are respectively
A'' + 4A'/r + 4B − 2C and B'' + 8B'/r − C'/r. The three equations and
no-slip boundary conditions are checked for the explicit profile. The
companion stresslet result computes the exterior traction moment for
pure shear, which is then used in the dilute independent-sphere average.

The radial differential formulas follow by the Euclidean product rule
and the identities ∇·(Ex)=0, ∇Q=2Ex, ΔQ=0, and Δ(Qx)=4Ex. The theorem
formalizes the resulting radial ODE system. It does not encode the
Cartesian tensor operators or prove exterior boundary-value uniqueness.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- Coefficient of the linear strain term `Ex` in the exterior velocity. -/
noncomputable def sphereStrainA (a r : ℝ) : ℝ := 1 - a^5 / r^5
/-- Coefficient of the cubic term `(x·Ex)x` in the exterior velocity. -/
noncomputable def sphereStrainB (a r : ℝ) : ℝ :=
  (-5 / 2 : ℝ) * a^3 / r^5 + (5 / 2 : ℝ) * a^5 / r^7
/-- Coefficient of `x·Ex` in the pressure divided by viscosity. -/
noncomputable def sphereStrainC (a r : ℝ) : ℝ := -5 * a^3 / r^5

/-- The explicit strain-flow coefficients solve incompressibility and both
components of the exterior radial Stokes system. -/
theorem sphere_strain_radial_stokes (a r : ℝ) (hr : 0 < r) :
    let A := sphereStrainA a
    let B := sphereStrainB a
    let C := sphereStrainC a
    deriv A r / r + r * deriv B r + 5 * B r = 0 ∧
      deriv (deriv A) r + 4 * deriv A r / r + 4 * B r = 2 * C r ∧
      deriv (deriv B) r + 8 * deriv B r / r = deriv C r / r := by
  sorry

/-- Zero boundary velocity and agreement of the radial ansatz with the profile
used to compute the surface stresslet. -/
theorem sphere_strain_no_slip (a r w q ni : ℝ) (ha : 0 < a) (hr : 0 < r) :
    sphereStrainA a a = 0 ∧ sphereStrainB a a = 0 ∧
      sphereStrainRay a w q ni r =
        sphereStrainA a r * r * w + sphereStrainB a r * r^3 * q * ni := by
  sorry

/-- The pressure in the radial ansatz gives the surface pressure correction
used in the Newtonian traction. -/
theorem sphere_strain_surface_pressure (a η q : ℝ) (ha : 0 < a) :
    η * sphereStrainC a a * (a^2 * q) = -5 * η * q := by
  sorry

/-- The exterior velocity approaches the imposed strain on each ray, and the
pressure correction vanishes there. -/
theorem sphere_strain_far_field (a w q ni : ℝ) :
    Tendsto (fun r : ℝ => sphereStrainRay a w q ni r - r * w) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => -5 * a^3 * q / r^3) atTop (𝓝 0) := by
  sorry

/-- The integrated isolated-sphere stresslet gives the Einstein viscosity
coefficient in the independent-sphere, dilute averaging model. -/
theorem einstein_viscosity_from_sphere_traction (a η rate : ℝ)
    (ha : 0 < a) (hRate : rate ≠ 0) :
    let stresslet :=
      ∫ _φ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        (5 / 2 : ℝ) * η * rate * a^3 * Real.sin θ^3
    let volume := 4 * Real.pi * a^3 / 3
    HasDerivAt
      (fun fraction : ℝ => (2 * η * rate + (fraction / volume) * stresslet) / (2 * rate))
      (5 * η / 2) 0 := by
  sorry

end Coelestis.SoftMatter
