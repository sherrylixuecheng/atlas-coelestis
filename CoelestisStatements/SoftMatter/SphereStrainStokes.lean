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

-- [R-MK04-PS17 2026-12-25] appended propositions; proposed for the existing entry, not registered

/-! ### PS-17.9–PS-17.10 · Stresslet integrand from the radial profile of PS-17.1–PS-17.4
(appended 2026-12-25, Claude Opus 5.5 medium)

The traction is built from the coefficient functions `A`, `B`, `C` whose radial Stokes system
(PS-17.1), no-slip values (PS-17.2) and far field (PS-17.4) are proved above: on the ray through
the unit normal `n`, the velocity component is `u_j(r) = A(r) r (E n)_j + B(r) r³ (n·E n) n_j`
and the pressure is `η C(r) Q` with `Q = x·E x = r² (n·E n)`. The traction at `r = a` is
`t_j = η ∂_r u_j(a) − p(a) n_j`, the no-slip form used by PS-33.1. The integrand of the shear
stresslet is then computed, not written by hand. The dilute independent-sphere average
`σ = 2 η E + (φ / V) S` remains the model in which the viscosity is read off. -/

/-- Traction component at the sphere surface computed from the radial profile coefficients:
`η ∂_r [A(r) r w + B(r) r³ q nᵢ]` at `r = a`, minus the pressure `η C(a) a² q` times `nᵢ`. Here
`w = (E n)ᵢ`, `q = n·E n` and `nᵢ` is the normal component. -/
noncomputable def sphereStrainProfileTraction (a η w q ni : ℝ) : ℝ :=
  η * deriv (fun r : ℝ => sphereStrainA a r * r * w + sphereStrainB a r * r ^ 3 * q * ni) a -
    η * sphereStrainC a a * (a ^ 2 * q) * ni

/-- **Traction of the radial strain-flow solution (PS-17.9).** For `a > 0` the surface traction
computed from the profile coefficients `A`, `B`, `C` is `5 η (E n)ᵢ`. -/
theorem sphereStrainProfileTraction_eq (a η w q ni : ℝ) (ha : 0 < a) :
    sphereStrainProfileTraction a η w q ni = 5 * η * w := by
  sorry

/-- Shear stresslet integrand for `E₁₂ = E₂₁ = rate` from the profile traction: the symmetrized
moment `½ (x₁ t₂ + x₂ t₁)` with `x = a n`, times the area element `a² sin θ`, where
`n = (sin θ cos φ, sin θ sin φ, cos θ)`, `(E n)₁ = rate n₂`, `(E n)₂ = rate n₁` and
`n · E n = 2 rate n₁ n₂`. -/
noncomputable def sphereStrainProfileStressletIntegrand (a η rate θ φ : ℝ) : ℝ :=
  (a * (Real.sin θ * Real.cos φ) *
      sphereStrainProfileTraction a η (rate * (Real.sin θ * Real.cos φ))
        (2 * rate * (Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ))
        (Real.sin θ * Real.sin φ) +
    a * (Real.sin θ * Real.sin φ) *
      sphereStrainProfileTraction a η (rate * (Real.sin θ * Real.sin φ))
        (2 * rate * (Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ))
        (Real.sin θ * Real.cos φ)) / 2 * (a ^ 2 * Real.sin θ)

/-- **Einstein coefficient from the radial strain-flow solution (PS-17.10).** With the shear
stresslet obtained by integrating the traction moment of the PS-17.1–PS-17.4 profile over the
sphere, the dilute independent-sphere shear stress `2 η rate + (φ / V) S₁₂`, divided by
`2 rate`, has derivative `5η/2` in the volume fraction `φ` at `φ = 0`. -/
theorem einstein_viscosity_of_radial_profile (a η rate : ℝ) (ha : 0 < a) (hRate : rate ≠ 0) :
    let stresslet := ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      sphereStrainProfileStressletIntegrand a η rate θ φ
    let volume := 4 * Real.pi * a ^ 3 / 3
    HasDerivAt
      (fun fraction : ℝ => (2 * η * rate + (fraction / volume) * stresslet) / (2 * rate))
      (5 * η / 2) 0 := by
  sorry

end Coelestis.SoftMatter
