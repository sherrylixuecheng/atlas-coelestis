import Coelestis.ParticlePhysics.PionPhaseJacobian

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : pionRadialEnergy 0 1 = 2 := by norm_num [pionRadialEnergy]

example : HasDerivAt (pionRadialEnergy 0) 2 1 := by
  simpa using (pion_radial_shell 2 0 1 (by norm_num) (by norm_num)
    (by norm_num [pionRadialEnergy])).1

private lemma sqrt_25 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Massive case `m = 3`, `p = 4`: `E = √25 + 4 = 9`. -/
example : pionRadialEnergy 3 4 = 9 := by
  rw [pionRadialEnergy, sqrt_25]
  norm_num

/-- On the shell `M = 9`: the radial Jacobian is `M/√(m² + p²) = 9/5` and the phase factor
is `p/(4M) = 1/9`; the shell root recovers `p = (81 − 9)/18 = 4`. -/
example : HasDerivAt (pionRadialEnergy 3) (9 / 5) 4 ∧
    (4 : ℝ) ^ 2 / (4 * Real.sqrt (3 ^ 2 + 4 ^ 2) * 4) / (9 / Real.sqrt (3 ^ 2 + 4 ^ 2)) = 1 / 9 ∧
    (4 : ℝ) = (9 ^ 2 - 3 ^ 2) / (2 * 9) := by
  have hshell : pionRadialEnergy 3 4 = 9 := by
    rw [pionRadialEnergy, sqrt_25]
    norm_num
  obtain ⟨hd, hj⟩ := pion_radial_shell 9 3 4 (by norm_num) (by norm_num) hshell
  refine ⟨?_, ?_, pion_radial_shell_root 9 3 4 (by norm_num) hshell⟩
  · rw [sqrt_25] at hd
    exact hd
  · rw [hj]
    norm_num

end Coelestis.ParticlePhysics
