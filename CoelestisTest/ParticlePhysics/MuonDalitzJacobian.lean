import Coelestis.ParticlePhysics.MuonDalitzJacobian

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

example : ∃ c : ℝ, -1 < c ∧ c < 1 ∧ 3 + 3 + muonRecoilEnergy 3 3 c = 9 := by
  have h := muon_dalitz_angular_jacobian 9 (2 / 3) (2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hlo, hhi, henergy, _⟩ := h
  norm_num at henergy
  exact ⟨c, hlo, hhi, by norm_num; exact henergy⟩

example : muonRecoilEnergy 3 4 0 = 5 := by
  norm_num [muonRecoilEnergy, show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq]

end Coelestis.ParticlePhysics
