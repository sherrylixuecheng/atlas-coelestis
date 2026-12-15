import Coelestis.Spectroscopy.KramersKronig

/-!
# Tests for the single-relaxation-pole Kramers–Kronig relations

A positive decay rate and a nonzero frequency give two nonzero limiting values with opposite
signs. At zero frequency the susceptibility is the reciprocal of the decay rate.
-/

namespace Coelestis.Spectroscopy.Test

open Complex Filter Topology Set

example : relaxationPole 2 0 = (1 / 2 : ℂ) := by
  norm_num [relaxationPole]

example :
    Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole 1) 1 p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole 1) 1 p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi / 2)) := by
  have h := relaxationPole_kramersKronig_components (a := 1) one_pos 1
  simp only [relaxationPole, inv_re, inv_im, normSq_apply] at h
  norm_num [div_eq_mul_inv] at h ⊢
  exact h

end Coelestis.Spectroscopy.Test
