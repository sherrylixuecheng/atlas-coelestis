import Coelestis.Microstructure.MullinsSekerkaMovingMode

/-!
# MK-12 · Parent-level moving-boundary instability criterion

The finite-sector witness and the moving-boundary linearization are combined
without introducing a new PDE assumption. The criterion is stated directly in
terms of the derivative of the explicit moving velocity at the spherical base.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- The explicit moving-boundary ansatz has a positive first variation for
some nonzero shape mode exactly above the quadrupole capillary threshold. -/
theorem mullinsSekerka_parent_moving_instability_iff
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧
      0 < deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0) ↔
      14 * Γ / Δ < R := by
  exact mullinsSekerka_moving_quadrupole_threshold Δ Γ R M hΔ hΓ hR hM

end Coelestis.Microstructure
