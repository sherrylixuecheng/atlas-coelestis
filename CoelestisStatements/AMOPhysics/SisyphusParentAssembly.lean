import CoelestisStatements.AMOPhysics.SisyphusIsotropicRecoil
import Mathlib
set_option autoImplicit false
namespace Coelestis.AMOPhysics
theorem sisyphus_parent_recoil_assembly (p R : ℝ) :
    (isotropicAxialRecoilMoment p 0 = 1 ∧ isotropicAxialRecoilMoment p 1 = 0 ∧
      isotropicAxialRecoilMoment p 2 = p ^ 2 / 3) ∧
    R * isotropicAxialRecoilMoment p 2 / 2 = R * p ^ 2 / 6 := by
  exact ⟨isotropic_axial_recoil_moments p, isotropic_recoil_diffusion p R⟩
end Coelestis.AMOPhysics
