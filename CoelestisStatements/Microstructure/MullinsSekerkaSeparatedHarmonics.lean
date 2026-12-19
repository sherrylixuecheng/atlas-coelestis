import CoelestisStatements.Microstructure.MullinsSekerkaOneSided

/-!
# MK-12 · Exterior harmonic extension of a spherical angular eigenmode

At a sphere of radius R, every angular eigenfunction with eigenvalue
−ℓ(ℓ+1) has an exterior extension (R/r)^(ℓ+1)Y. Compute its
Laplacian in the spherical chart (u, φ), where u = cos θ and |u| < 1,
and its value, decay, and radial derivative at the reference sphere.
The angular eigenfunction is supplied. Construction and completeness
of the spherical eigenspaces and uniqueness of the exterior problem are
separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- The angular Laplacian in the chart u = cos θ, away from the poles. -/
noncomputable def mullinsSekerkaAngularLaplace (Y : ℝ → ℝ → ℝ) (u φ : ℝ) : ℝ :=
  deriv (fun v => (1 - v ^ 2) * deriv (fun w => Y w φ) v) u +
    (1 - u ^ 2)⁻¹ * deriv (deriv (Y u)) φ

/-- The exterior disturbance whose angular profile is Y and mode degree is m + 1. -/
noncomputable def mullinsSekerkaSeparatedMode (m : ℕ) (R : ℝ)
    (Y : ℝ → ℝ → ℝ) (r u φ : ℝ) : ℝ :=
  (R / r) ^ (m + 2) * Y u φ

/-- A separated spherical eigenmode gives an actual exterior harmonic function in the chart. -/
theorem mullinsSekerka_separated_harmonic (m : ℕ) (R r u φ : ℝ)
    (Y : ℝ → ℝ → ℝ) (hr : 0 < r)
    (hu : Differentiable ℝ (fun v => Y v φ)) (hφ : Differentiable ℝ (Y u))
    (hflux : DifferentiableAt ℝ (fun v => (1 - v ^ 2) * deriv (fun w => Y w φ) v) u)
    (hφ₂ : DifferentiableAt ℝ (deriv (Y u)) φ)
    (hY : mullinsSekerkaAngularLaplace Y u φ =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y u φ) :
    let F := mullinsSekerkaSeparatedMode m R Y
    r ^ 2 * deriv (deriv fun s => F s u φ) r + 2 * r * deriv (fun s => F s u φ) r +
      mullinsSekerkaAngularLaplace (F r) u φ = 0 := by
  sorry

/-- The exterior mode decays and realizes its Dirichlet and Neumann traces. -/
theorem mullinsSekerka_separated_trace (m : ℕ) (R u φ : ℝ)
    (Y : ℝ → ℝ → ℝ) (hR : 0 < R) :
    Tendsto (fun r => mullinsSekerkaSeparatedMode m R Y r u φ) atTop (𝓝 0) ∧
    mullinsSekerkaSeparatedMode m R Y R u φ = Y u φ ∧
    HasDerivAt (fun r => mullinsSekerkaSeparatedMode m R Y r u φ)
      (-((m : ℝ) + 2) / R * Y u φ) R := by
  sorry

end Coelestis.Microstructure
