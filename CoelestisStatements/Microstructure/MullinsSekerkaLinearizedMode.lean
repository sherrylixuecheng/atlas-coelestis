import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode
import CoelestisStatements.Microstructure.MullinsSekerkaSeparatedHarmonics

/-!
# MK-12 · The three scalar inputs from the linearized free-boundary problem, per mode

Version: one-sided quasistatic Mullins–Sekerka problem for a sphere of radius R, frozen
during the linear analysis, with capillary coefficient Γ, far-field driving Δ and positive
conversion factor M from exterior normal gradient to normal velocity. The base field is the
explicit radial field `mullinsSekerkaRadialField` (unique by MK-27.1). The interface is
displaced by h(t, u, φ) = δ(t) Y(u, φ), where Y is an angular eigenfunction of degree
ℓ = m + 1 in the chart u = cos θ (eigenvalue −ℓ(ℓ+1), supplied, nonzero at the angular
point used). The exterior disturbance is the separated field F(t, r) Y(u, φ).

Hypotheses, all explicit and taken at one angular point (u, φ) with Y(u, φ) ≠ 0:
- the disturbance is harmonic in the spherical chart for r > R and decays as r → ∞,
  and it is continuous up to the sphere from outside;
- linearized Gibbs–Thomson: u₀'(R) h + F(R) Y = Γ κ₁, with the linearized curvature
  κ₁ = −(2h + Δ_S h)/R² of a radial graph R + h over the sphere (the Jacobi operator of the
  sphere; MK-48 derives it for axisymmetric graphs, the general graph is an input here);
- linearized Stefan condition: ∂ₜh = M (u₀''(R) h + ∂ᵣ⁺(F Y)(R)), with the outer
  one-sided radial derivative.

Derived, not supplied: the curvature correction m(m+3)Γ/R² of the interfacial amplitude, the
exterior Dirichlet-to-Neumann multiplier −(m+2)/R (from uniqueness of decaying solutions of
the radial Euler equation), and the flux relation δ' = σ δ with σ =
`mullinsSekerkaModeGrowth`, so δ(t) = δ(0) e^{σt}. Together with MK-23.1 this gives the
Mullins–Sekerka threshold from the linearized problem.

Not covered: the curvature linearization of a non-axisymmetric graph, completeness of the
spherical-harmonic decomposition (the statement is per mode), the time dependence of R,
diffusion inside the particle, and nonlinear stability.

Proof sketch: the Wronskian of the radial equation against r^{-(m+2)} is constant, so
(m+2) f + r f' = C r^{m+1}; integrating, r^{m+2} f = D + C r^{2m+3}/(2m+3); decay forces
C = 0. The Gibbs–Thomson and Stefan relations are divided by Y(u, φ).
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Microstructure

/-- The radial base field has the Coulomb derivative off the origin. -/
theorem mullinsSekerka_radialField_hasDerivAt (Δ Γ R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (mullinsSekerkaRadialField Δ Γ R) ((Δ - 2 * Γ / R) * R / r ^ 2) r := by
  sorry

/-- First and second radial derivatives of the base field at the sphere. -/
theorem mullinsSekerka_radialField_base_derivs (Δ Γ R : ℝ) (hR : 0 < R) :
    deriv (mullinsSekerkaRadialField Δ Γ R) R = mullinsSekerkaBaseGradient Δ Γ R ∧
    deriv (deriv (mullinsSekerkaRadialField Δ Γ R)) R =
      -2 * mullinsSekerkaBaseGradient Δ Γ R / R := by
  sorry

/-- The chart angular Laplacian is linear under constant amplitudes. -/
theorem mullinsSekerka_angularLaplace_const_mul (c : ℝ) (Y : ℝ → ℝ → ℝ) (u φ : ℝ) :
    mullinsSekerkaAngularLaplace (fun u' φ' => c * Y u' φ') u φ =
      c * mullinsSekerkaAngularLaplace Y u φ := by
  sorry

/-- The spherical-chart Laplacian of a separated field f(r) Y(u, φ). -/
theorem mullinsSekerka_separated_laplace_reduce (f : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (r u φ : ℝ) :
    r ^ 2 * deriv (deriv fun s => f s * Y u φ) r + 2 * r * deriv (fun s => f s * Y u φ) r +
      mullinsSekerkaAngularLaplace (fun u' φ' => f r * Y u' φ') u φ =
    (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * Y u φ +
      f r * mullinsSekerkaAngularLaplace Y u φ := by
  sorry

/-- Decaying exterior solutions of the radial Euler equation of degree m + 1 are the
pure Coulomb-type powers: f(r) = f(R) (R/r)^(m+2) for r ≥ R. -/
theorem mullinsSekerka_exterior_radial_unique (m : ℕ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hf : ∀ r > R, DifferentiableAt ℝ f r)
    (hf' : ∀ r > R, DifferentiableAt ℝ (deriv f) r)
    (hODE : ∀ r > R, r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * f r)
    (hDecay : Tendsto f atTop (𝓝 0))
    (hCont : ContinuousWithinAt f (Ici R) R) :
    ∀ r ≥ R, f r = f R * (R / r) ^ (m + 2) := by
  sorry

/-- Exterior Dirichlet-to-Neumann multiplier for a decaying mode: the outer radial
derivative at the sphere is −(m+2)/R times the trace. -/
theorem mullinsSekerka_exterior_dtn (m : ℕ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hfR : ∀ r ≥ R, f r = f R * (R / r) ^ (m + 2)) :
    HasDerivWithinAt f (-((m : ℝ) + 2) / R * f R) (Ici R) R := by
  sorry

/-- MK-12, per mode: the linearized one-sided quasistatic free-boundary problem yields the
three scalar inputs of the Mullins–Sekerka mode law (curvature correction of the interfacial
amplitude, exterior Dirichlet-to-Neumann multiplier, flux relation) and the exponential
evolution δ(t) = δ(0) e^{σt} of the shape amplitude, σ = `mullinsSekerkaModeGrowth`. -/
theorem mullinsSekerka_linearized_mode_law
    (m : ℕ) (Δ Γ R M : ℝ) (hR : 0 < R) (Y : ℝ → ℝ → ℝ) (u φ : ℝ)
    (hY : mullinsSekerkaAngularLaplace Y u φ = -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y u φ)
    (hY0 : Y u φ ≠ 0)
    (δ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ t, ∀ r > R, DifferentiableAt ℝ (F t) r)
    (hF' : ∀ t, ∀ r > R, DifferentiableAt ℝ (deriv (F t)) r)
    (hHarm : ∀ t, ∀ r > R,
      r ^ 2 * deriv (deriv fun s => F t s * Y u φ) r + 2 * r * deriv (fun s => F t s * Y u φ) r +
        mullinsSekerkaAngularLaplace (fun u' φ' => F t r * Y u' φ') u φ = 0)
    (hDecay : ∀ t, Tendsto (F t) atTop (𝓝 0))
    (hCont : ∀ t, ContinuousWithinAt (F t) (Ici R) R)
    (hGT : ∀ t, deriv (mullinsSekerkaRadialField Δ Γ R) R * (δ t * Y u φ) + F t R * Y u φ =
      -Γ * (2 * (δ t * Y u φ) +
        mullinsSekerkaAngularLaplace (fun u' φ' => δ t * Y u' φ') u φ) / R ^ 2)
    (hδ : Differentiable ℝ δ)
    (hStefan : ∀ t, deriv δ t * Y u φ =
      M * (deriv (deriv (mullinsSekerkaRadialField Δ Γ R)) R * (δ t * Y u φ) +
        derivWithin (F t) (Ici R) R * Y u φ)) :
    (∀ t, F t R =
      ((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R) * δ t) ∧
    (∀ t, ∀ r ≥ R, F t r = F t R * (R / r) ^ (m + 2)) ∧
    (∀ t, derivWithin (F t) (Ici R) R = -((m : ℝ) + 2) / R * F t R) ∧
    (∀ t, deriv δ t = mullinsSekerkaModeGrowth m Δ Γ R M * δ t) ∧
    (∀ t, δ t = δ 0 * Real.exp (mullinsSekerkaModeGrowth m Δ Γ R M * t)) := by
  sorry

end Coelestis.Microstructure
