import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode

/-!
# MK-12 · Exterior harmonic quadrupole at a spherical interface

In the axisymmetric coordinate `u = cos θ`, the spherical Laplacian
multiplied by `r²` is `r² ∂ᵣ² + 2r ∂ᵣ + ∂ᵤ((1-u²) ∂ᵤ)`.
The explicit mode `(R/r)³ (3u²-1)/2` solves this equation and has
the required Dirichlet-to-Neumann multiplier at the unperturbed sphere.
At the equator its polar jet gives the angular input to the existing
moving-boundary calculation. The result is linearized and one-sided.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- Axisymmetric solid harmonic of degree two, normalized at radius `R`. -/
noncomputable def mullinsSekerkaQuadrupole (R r u : ℝ) : ℝ :=
  (R / r) ^ 3 * ((3 * u ^ 2 - 1) / 2)

/-- Spherical axisymmetric Laplace operator multiplied by the radial square. -/
noncomputable def mullinsSekerkaAxisLaplace (f : ℝ → ℝ → ℝ) (r u : ℝ) : ℝ :=
  r ^ 2 * deriv (deriv fun s => f s u) r + 2 * r * deriv (fun s => f s u) r +
    deriv (fun v => (1 - v ^ 2) * deriv (f r) v) u

/-- The exterior quadrupole is harmonic in spherical coordinates. -/
theorem mullinsSekerka_quadrupole_harmonic (R r u : ℝ) (hr : 0 < r) :
    mullinsSekerkaAxisLaplace (mullinsSekerkaQuadrupole R) r u = 0 := by
  sorry

/-- The harmonic disturbance decays in the far field. -/
theorem mullinsSekerka_quadrupole_far (R u : ℝ) :
    Tendsto (fun r => mullinsSekerkaQuadrupole R r u) atTop (𝓝 0) := by
  sorry

/-- Boundary value and normal derivative of the actual harmonic mode. -/
theorem mullinsSekerka_quadrupole_trace (R u : ℝ) (hR : 0 < R) :
    mullinsSekerkaQuadrupole R R u = (3 * u ^ 2 - 1) / 2 ∧
      HasDerivAt (fun r => mullinsSekerkaQuadrupole R r u)
        (-(3 : ℝ) / R * ((3 * u ^ 2 - 1) / 2)) R := by
  sorry

/-- Polar values and derivatives of the actual quadrupole at the equator. -/
theorem mullinsSekerka_quadrupole_polar_jet :
    let g := fun θ : ℝ => (3 * (Real.cos θ) ^ 2 - 1) / 2
    g (Real.pi / 2) = -1 / 2 ∧
      HasDerivAt g 0 (Real.pi / 2) ∧
      HasDerivAt (deriv g) 3 (Real.pi / 2) := by
  sorry

/-- The sign of the equatorial perturbation divided by its displacement
is the quadrupole growth sign. The equatorial value of the displacement
mode is `-1/2`, its polar slope is zero, and its second derivative is `3`. -/
theorem mullinsSekerka_quadrupole_equator_growth (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hR : 0 < R) (hM : 0 < M) :
    0 < (-2 : ℝ) * deriv (mullinsSekerkaMovingVelocity 1 Δ Γ R M
      (-1 / 2) 0 3 0 (fun _ => 0)) 0 ↔ 14 * Γ / Δ < R := by
  sorry

end Coelestis.Microstructure
