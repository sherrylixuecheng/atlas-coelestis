import Coelestis.AMOPhysics.SisyphusIsotropicRecoil
set_option autoImplicit false
namespace Coelestis.AMOPhysics
/-- Human reference: the isotropic recoil averaging used in Sisyphus cooling
is the angular-moment step in Dalibard et al., JOSA B 6 (1989), 2023,
https://doi.org/10.1364/JOSAB.6.002023. -/
theorem sisyphus_parent_recoil_assembly (p R : ℝ) :
    (isotropicAxialRecoilMoment p 0 = 1 ∧ isotropicAxialRecoilMoment p 1 = 0 ∧
      isotropicAxialRecoilMoment p 2 = p ^ 2 / 3) ∧
    R * isotropicAxialRecoilMoment p 2 / 2 = R * p ^ 2 / 6 :=
  ⟨isotropic_axial_recoil_moments p, isotropic_recoil_diffusion p R⟩
end Coelestis.AMOPhysics
