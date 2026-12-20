import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode
set_option autoImplicit false
namespace Coelestis.Microstructure
 theorem mullinsSekerka_parent_threshold_witness
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    14 * Γ / Δ < R →
    ∃ m : ℕ, 0 < m ∧
      0 < deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0 := by sorry
end Coelestis.Microstructure
