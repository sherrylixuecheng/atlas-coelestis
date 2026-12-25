import Mathlib

/-!
# AM-23 · Sisyphus balance with axial recoil

Add isotropic emission recoil, projected on the axis, to the retained
dipole diffusion term. For fixed scattering rate the resulting
temperature has an exact recoil floor R p² Γ / (18 ℏ k² d) and a
modified saturation threshold. Both diffusion terms are one half of the
second Kramers–Moyal moment, so k_B T = D/A: the dipole term is the
force-correlation integral and isotropic emission recoil contributes
R p²/6 (`isotropic_recoil_diffusion` in `SisyphusIsotropicRecoil`).
Absorption recoil is not included. The scattering rate is an input;
the optical generator and other diffusion terms are not derived.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Recoil is additive at the diffusion-coefficient level. -/
theorem sisyphus_recoil_modified_threshold (ℏ k d Γ s p R : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) :
    let D := 3 / 4 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s + R * p ^ 2 / 6
    let A := 3 * ℏ * k ^ 2 * d / Γ
    D / A < ℏ * Γ / 2 ↔
      d * s + 2 * R * p ^ 2 * Γ / (9 * ℏ ^ 2 * k ^ 2 * d) < 2 * Γ := by
  dsimp
  have hA : 0 < 3 * ℏ * k ^ 2 * d / Γ := by positivity
  rw [div_lt_iff₀ hA]
  have hscale : 0 < 3 * ℏ ^ 2 * k ^ 2 * d / (4 * Γ) := by positivity
  have hleft :
      (d * s + 2 * R * p ^ 2 * Γ / (9 * ℏ ^ 2 * k ^ 2 * d)) *
        (3 * ℏ ^ 2 * k ^ 2 * d / (4 * Γ)) =
      3 / 4 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s + R * p ^ 2 / 6 := by
    field_simp [hℏ.ne', hk.ne', hd.ne', hΓ.ne'] <;> ring
  have hright : 2 * Γ * (3 * ℏ ^ 2 * k ^ 2 * d / (4 * Γ)) =
      ℏ * Γ / 2 * (3 * ℏ * k ^ 2 * d / Γ) := by
    field_simp [hΓ.ne'] <;> ring
  rw [← hleft, ← hright]
  exact mul_lt_mul_iff_left₀ hscale

end Coelestis.AMOPhysics
