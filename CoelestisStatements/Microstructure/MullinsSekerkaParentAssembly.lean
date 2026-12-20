import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode

/-! Statement assembled from the human proof route: Mullins–Sekerka 1963, DOI 10.1063/1.1702607. Remaining physical derivations are explicit assumptions. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

theorem mullinsSekerka_parent_moving_instability_iff
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧
      0 < deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0) ↔
      14 * Γ / Δ < R := by
  exact mullinsSekerka_moving_quadrupole_threshold Δ Γ R M hΔ hΓ hR hM

end Coelestis.Microstructure
