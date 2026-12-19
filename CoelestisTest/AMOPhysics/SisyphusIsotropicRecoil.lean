import Coelestis.AMOPhysics.SisyphusIsotropicRecoil

set_option autoImplicit false
namespace Coelestis.AMOPhysics

example : isotropicAxialRecoilMoment 3 2 = 3 := by
  rw [(isotropic_axial_recoil_moments 3).2.2]
  norm_num

example : (6 : ℝ) * isotropicAxialRecoilMoment 1 2 / 2 = 1 := by
  rw [isotropic_recoil_diffusion]
  norm_num

end Coelestis.AMOPhysics
