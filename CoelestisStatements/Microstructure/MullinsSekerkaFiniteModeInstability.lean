import CoelestisStatements.Microstructure.MullinsSekerkaSectoralModes

/-!
# MK-12 · Scope-closed finite spherical-harmonic instability

Fix one sectoral spherical harmonic of degree `ℓ = m + 1`, with `m > 0`.
For a positive far-field driving `Δ`, positive radius `R`, and positive
mobility factor `M`, the supplied one-sided quasistatic flux law has positive
first variation exactly when the radius crosses that mode's capillary
threshold.  This records one finite mode and its explicit harmonic profile.

The statement does not claim the complete Mullins–Sekerka free-boundary
linearization, completeness of spherical harmonics, or a critical-radius
theorem after optimizing over all modes.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

theorem mullinsSekerka_finite_mode_instability
    (m : ℕ) (hm : 0 < m) (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hR : 0 < R) (hM : 0 < M) :
    let Y := mullinsSekerkaSectoral m
    let G := mullinsSekerkaBaseGradient Δ Γ R
    let A := -Γ * (mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / R ^ 2 - G
    let F := mullinsSekerkaSeparatedMode m R Y
    0 < M * (-2 * G / R + deriv (fun r => A * F r 0 0) R) ↔
      Γ * mullinsSekerkaModeFactor m / Δ < R := by
  sorry

end Coelestis.Microstructure
