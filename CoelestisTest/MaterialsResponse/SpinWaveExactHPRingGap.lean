import Coelestis.MaterialsResponse.SpinWaveExactHPRingGap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MR-09 · The first two positive energies on the four-site spin-one ring

The exact one-particle gap is 4 at N=4, J=1 and twiceSpin=2. The Fourier
state opposite the zero momentum has a strictly larger exact energy 8.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open SecondQuantization.Bosonic

noncomputable section

private lemma four_site_gap : exactHPOneParticleGap 4 1 2 = 4 := by
  have hAngle : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  norm_num [exactHPOneParticleGap, hAngle, Real.cos_pi_div_two]

example : ∃ v : EuclideanSpace ℂ (ZMod 4), v ≠ 0 ∧
    exactHPExcitationHamiltonian 1 2 (oneParticleEmbedding v) = (4 : ℂ) • oneParticleEmbedding v := by
  have hGap := exactHP_oneParticle_spectral_gap (by decide : 2 < 4) 1 one_pos 2 (by decide)
  have hFirst := hGap.2.2.1
  rw [four_site_gap] at hFirst
  simpa using hFirst

example : let ψ := oneParticleEmbedding (ZMod.fourierBasis (N := 4) 2)
    ψ ≠ 0 ∧ exactHPExcitationHamiltonian 1 2 ψ = (8 : ℂ) • ψ := by
  dsimp only
  have h := exactHPExcitationHamiltonian_fourierMode (by decide : 2 < 4) 1 1 one_ne_zero 2
    (by decide) (2 : ZMod 4)
  dsimp only at h
  have hEnergy : Models.Heisenberg.dispersion ((1 : ℝ) * (2 : ℕ)) 1
      (Models.Heisenberg.wavevector 1 (2 : ZMod 4)) = 8 := by
    rw [Models.Heisenberg.dispersion_wavevector _ _ one_ne_zero]
    have hval : (2 : ZMod 4).val = 2 := by decide
    have hAngle : 2 * Real.pi * ((2 : ℝ) / 4) = Real.pi := by ring
    unfold ZMod.cyclicLaplacianEigenvalue
    rw [hval]
    change 2 * (1 * 2) * (1 - Real.cos (2 * Real.pi * ((2 : ℝ) / 4))) = 8
    rw [hAngle, Real.cos_pi]
    norm_num
  rw [hEnergy] at h
  simpa using h

end
end Coelestis.MaterialsResponse
