import Mathlib

/-!
# AM-24 · Axial recoil diffusion for isotropic spontaneous emission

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
  unfold isotropicAxialRecoilMoment
  simp only [pow_zero, pow_one, mul_pow, intervalIntegral.integral_const_mul]
  have h₁ : (∫ u in (-1 : ℝ)..1, u) = 0 := by
    simpa using (show (∫ u in (-1 : ℝ)..1, u ^ (1 : ℕ)) = 0 by rw [integral_pow]; norm_num)
  have hp : (∫ u in (-1 : ℝ)..1, p * u) = p * (∫ u in (-1 : ℝ)..1, u) :=
    intervalIntegral.integral_const_mul p (fun u : ℝ => u)
  rw [hp, h₁, integral_pow]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem isotropic_recoil_diffusion (p R : ℝ) :
    R * isotropicAxialRecoilMoment p 2 / 2 = R * p ^ 2 / 6 := by
  rw [(isotropic_axial_recoil_moments p).2.2]
  ring

theorem isotropic_recoil_diffusion_zero_momentum (R : ℝ) :
    R * isotropicAxialRecoilMoment 0 2 / 2 = 0 := by
  rw [(isotropic_axial_recoil_moments 0).2.2]
  norm_num

end Coelestis.AMOPhysics
