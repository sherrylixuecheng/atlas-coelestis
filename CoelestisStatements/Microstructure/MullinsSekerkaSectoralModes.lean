import CoelestisStatements.Microstructure.MullinsSekerkaSeparatedHarmonics

/-!
# MK-12 · Explicit sectoral shape modes at every spherical degree ℓ ≥ 2

With u = cos θ, take the real sectoral harmonic
((1-u^2)^{\ell/2}\cos(\ell\phi)), where ℓ = m + 1. The function is
periodic in azimuth and equals one at (u, φ) = (0, 0). Direct calculation
of the polar and azimuthal derivatives gives the eigenvalue −ℓ(ℓ+1)
away from the poles. Its separated radial extension is harmonic.
In the one-sided linearized Gibbs–Thomson and normal-flux law, using
this actual angular profile and its radial trace gives the predicted
growth threshold in every degree. The remaining azimuthal orders and
spectral completeness of the exterior boundary problem are separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- A real sectoral harmonic of degree ℓ = m + 1. -/
noncomputable def mullinsSekerkaSectoral (m : ℕ) (u φ : ℝ) : ℝ :=
  (1 - u ^ 2) ^ (((m : ℝ) + 1) / 2) * Real.cos (((m : ℝ) + 1) * φ)

/-- The angular eigenvalue of the explicit sectoral mode, away from the poles. -/
theorem mullinsSekerka_sectoral_eigenvalue (m : ℕ) (hm : 0 < m)
    (u φ : ℝ) (hu : 0 < 1 - u ^ 2) :
    mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) u φ =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * mullinsSekerkaSectoral m u φ := by
  sorry

/-- The explicit mode is azimuthally periodic and nonzero at the reference equator. -/
theorem mullinsSekerka_sectoral_periodic_normalized (m : ℕ) :
    (∀ u : ℝ, Function.Periodic (mullinsSekerkaSectoral m u) (2 * Real.pi)) ∧
      mullinsSekerkaSectoral m 0 0 = 1 := by
  sorry

/-- The sectoral exterior field is harmonic in the spherical chart. -/
theorem mullinsSekerka_sectoral_exterior_harmonic (m : ℕ) (hm : 0 < m)
    (R r u φ : ℝ) (hr : 0 < r) (hu : 0 < 1 - u ^ 2) :
    let F := mullinsSekerkaSeparatedMode m R (mullinsSekerkaSectoral m)
    r ^ 2 * deriv (deriv fun s => F s u φ) r + 2 * r * deriv (fun s => F s u φ) r +
      mullinsSekerkaAngularLaplace (F r) u φ = 0 := by
  sorry

/-- The sectoral profile realizes the degreewise growth threshold in the linearized
one-sided flux law. The capillary trace uses the actual angular Laplacian. -/
theorem mullinsSekerka_sectoral_growth_threshold (m : ℕ) (hm : 0 < m)
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hR : 0 < R) (hM : 0 < M) :
    let Y := mullinsSekerkaSectoral m
    let G := mullinsSekerkaBaseGradient Δ Γ R
    let A := -Γ * (mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / R ^ 2 - G
    let F := mullinsSekerkaSeparatedMode m R Y
    0 < M * (-2 * G / R + deriv (fun r => A * F r 0 0) R) ↔
      Γ * mullinsSekerkaModeFactor m / Δ < R := by
  sorry

end Coelestis.Microstructure
