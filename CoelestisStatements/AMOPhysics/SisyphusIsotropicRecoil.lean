import Mathlib

/-!
# AM-23 · Axial recoil diffusion for isotropic spontaneous emission

The direction cosine of an isotropic emission relative to an axis is
uniform on [−1,1]. At fixed photon momentum p its axial recoil has
zero mean and variance p²/3. A scattering rate R therefore contributes
Rp²/6 to the coefficient defined as one half of the second
Kramers–Moyal moment. This only evaluates the spontaneous emission
part of momentum diffusion. The optical pumping rates and dipole-force
noise are separate.
-/

set_option autoImplicit false
open intervalIntegral

namespace Coelestis.AMOPhysics

noncomputable def isotropicAxialRecoilMoment (p : ℝ) (n : ℕ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, (p * u) ^ n) / 2

theorem isotropic_axial_recoil_moments (p : ℝ) :
    isotropicAxialRecoilMoment p 0 = 1 ∧
    isotropicAxialRecoilMoment p 1 = 0 ∧
    isotropicAxialRecoilMoment p 2 = p ^ 2 / 3 := by
  sorry
theorem isotropic_recoil_diffusion (p R : ℝ) :
    R * isotropicAxialRecoilMoment p 2 / 2 = R * p ^ 2 / 6 := by
  sorry
end Coelestis.AMOPhysics
