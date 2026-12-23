import Mathlib

/-!
# AM-23 · Sisyphus balance with axial recoil

Add the axial second jump moment per unit time to the retained dipole
term. For fixed scattering rate the resulting temperature has an exact
recoil floor and a modified saturation threshold. Both diffusion terms
use the second-growth-moment convention. The scattering rate is an
input; the optical generator and other diffusion terms are not derived.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Recoil is additive at the diffusion-coefficient level. -/
theorem sisyphus_recoil_modified_threshold (ℏ k d Γ s p R : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) :
    let D := 3 / 4 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s + R * p ^ 2 / 3
    let A := 3 * ℏ * k ^ 2 * d / Γ
    D / A < ℏ * Γ / 2 ↔
      d * s + 4 * R * p ^ 2 * Γ / (9 * ℏ ^ 2 * k ^ 2 * d) < 2 * Γ := by
  sorry

end Coelestis.AMOPhysics
