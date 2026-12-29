import Coelestis.CondensedMatter.LandauFermiSurfaceDOS

/-!
# CD-97 · Occupied momentum ball and response tests

At mass two the parabolic dispersion has Fermi momentum two at energy one.
An energy shift of slope three changes one channel at slope `6/π²` for ℏ one.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

private noncomputable def testRadius (e : ℝ) : ℝ := Real.sqrt (4 * e)

example : fermiBallParticleDensity (1 / 2) 3 = 72 / Real.pi ^ 2 := by
  rw [fermi_ball_particle_density_eq (by norm_num) (by norm_num)]
  field_simp [Real.pi_pos.ne'] <;> ring

example :
    HasDerivAt (fun t => fermiBallParticleDensity 1 (testRadius (1 + t * 3)) / 2)
      (6 / Real.pi ^ 2) 0 := by
  let disp (p : ℝ) := p ^ 2 / 4
  have hFermi : testRadius 1 = 2 := by
    unfold testRadius
    rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hRadius : ContinuousAt testRadius 1 := by unfold testRadius; fun_prop
  have hDispersion : HasDerivAt disp ((2 : ℝ) / 2) 2 := by
    have hd := ((hasDerivAt_id' (2 : ℝ)).fun_pow 2).div_const 4
    norm_num [disp] at hd ⊢
    exact hd
  have hInverse : ∀ᶠ e in 𝓝 (1 : ℝ), disp (testRadius e) = e := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with e (he : 0 < e)
    unfold disp testRadius
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h := fermi_ball_single_spin_occupation_response disp testRadius 3
    (mass := 2) (pF := 2) (ħ := 1) (εF := 1)
    (by norm_num) (by norm_num) (by norm_num) hFermi hRadius hDispersion hInverse
  convert h using 1
  unfold fermiDOS
  field_simp [Real.pi_pos.ne'] <;> ring

end Coelestis.CondensedMatter
