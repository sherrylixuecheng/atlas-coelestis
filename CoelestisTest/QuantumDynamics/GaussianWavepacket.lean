import Coelestis.QuantumDynamics.GaussianWavepacket

/-!
# Gaussian wavepacket checks (QD-15)

A translating free packet has a nonzero Riccati velocity at time zero.
A spatial evaluation of its initial profile checks the shifted exponent.
-/

namespace Coelestis.QuantumDynamics

open Complex

example :
    ∀ x : ℝ, I * deriv (fun t : ℝ =>
      gaussianWavepacket t 1 (-1 + 2 * I * (t : ℂ)) (-(I / 2) * (t : ℂ)) x) 0 =
      -(1 / 2 : ℂ) * deriv (deriv (gaussianWavepacket 0 1 (-1) 0)) x := by
  have hq := hasDerivAt_id (0 : ℝ)
  have hp := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hCast := hq.ofReal_comp
  have ha : HasDerivAt (fun t : ℝ => -1 + 2 * I * (t : ℂ)) (2 * I) 0 := by
    simpa using (hCast.const_mul (2 * I)).const_add (-1)
  have hg : HasDerivAt (fun t : ℝ => -(I / 2) * (t : ℂ)) (-(I / 2)) 0 := by
    simpa using hCast.const_mul (-(I / 2))
  have hDecay : (-1 + 2 * I * ((0 : ℝ) : ℂ)).re < 0 := by norm_num
  have hSolution :=
    (gaussianWavepacket_schrodinger_iff id (fun _ => 1) _ _ 0 1 0 0 0 0 _ _
      hq hp ha hg hDecay).2 (by
        norm_num
        constructor <;> ring_nf <;> norm_num [Complex.I_sq])
  simpa using hSolution

example : gaussianWavepacket 0 1 (-1) 0 2 = exp (-4 + 2 * I) := by
  norm_num [gaussianWavepacket]
  congr 1
  ring

end Coelestis.QuantumDynamics
