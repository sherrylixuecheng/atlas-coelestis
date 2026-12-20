import Coelestis.Microstructure.MullinsSekerkaSectoralModes

/-!
# MK-12 · Scope-closed finite spherical-harmonic instability

This assembly closes one fixed sectoral mode of the one-sided quasistatic
spherical model.  It deliberately leaves the full free-boundary derivation,
mode completeness, and the all-mode critical-radius optimization outside its
scope.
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
  exact mullinsSekerka_sectoral_growth_threshold m hm Δ Γ R M hΔ hR hM

end Coelestis.Microstructure
