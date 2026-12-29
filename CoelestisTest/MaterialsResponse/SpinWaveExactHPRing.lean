import Coelestis.MaterialsResponse.SpinWaveExactHPRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MR-09 · Exact spin-one ring with four sites

At exchange J=1 and twiceSpin=2, the shifted exact Hamiltonian has hopping
matrix element −2 from site zero to site one.
The nonzero Fourier state at label one has exact excitation energy 4.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open SecondQuantization.Bosonic

noncomputable section

local notation "Site" => ZMod 4

private def siteZero : EuclideanSpace ℂ Site := EuclideanSpace.single 0 1

example : annihilate (1 : Site) (exactHPExcitationHamiltonian 1 2 (oneParticleEmbedding siteZero)) =
    (-2 : ℂ) • basisState (vacuum : Occupation Site) := by
  have hQuadratic : Models.Heisenberg.QuadraticMagnon.excitationHamiltonian (N := 4) 1 2
      (oneParticleEmbedding siteZero) =
        oneParticleEmbedding (ZMod.cyclicLaplacian ((1 : ℝ) * (2 : ℕ)) siteZero) := by
    change ((Models.Heisenberg.QuadraticMagnon.excitationHamiltonian (N := 4) 1 2).comp
      oneParticleEmbedding) siteZero =
        (oneParticleEmbedding.comp (ZMod.cyclicLaplacian ((1 : ℝ) * (2 : ℕ)))) siteZero
    rw [Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_comp_oneParticleEmbedding]
  rw [(exactHPExcitationHamiltonian_oneParticle (by decide : 2 < 4) 1 2 (by decide) siteZero).1,
    hQuadratic, annihilate_oneParticleEmbedding]
  have hHop : (ZMod.cyclicLaplacian ((1 : ℝ) * (2 : ℕ)) siteZero) (1 : Site) = -2 := by
    have h10 : (1 : Site) ≠ 0 := by decide
    have h20 : (1 + 1 : Site) ≠ 0 := by decide
    simp [siteZero, ZMod.cyclicLaplacian, PiLp.single_apply, h10, h20]
  rw [hHop]

example : let ψ := oneParticleEmbedding (ZMod.fourierBasis (N := 4) 1)
    ψ ≠ 0 ∧ exactHPExcitationHamiltonian 1 2 ψ = (4 : ℂ) • ψ := by
  dsimp only
  have h := exactHPExcitationHamiltonian_fourierMode (by decide : 2 < 4) 1 1 one_ne_zero 2
    (by decide) (1 : Site)
  dsimp only at h
  have hEnergy : Models.Heisenberg.dispersion ((1 : ℝ) * (2 : ℕ)) 1
      (Models.Heisenberg.wavevector 1 (1 : Site)) = 4 := by
    rw [Models.Heisenberg.dispersion_wavevector _ _ one_ne_zero]
    have hval : (1 : Site).val = 1 := by decide
    have hAngle : 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 := by ring
    unfold ZMod.cyclicLaplacianEigenvalue
    rw [hval]
    change 2 * (1 * 2) * (1 - Real.cos (2 * Real.pi * ((1 : ℝ) / 4))) = 4
    norm_num [hAngle, Real.cos_pi_div_two]
  rw [hEnergy] at h
  simpa using h

end
end Coelestis.MaterialsResponse
