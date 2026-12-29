import CoelestisStatements.MaterialsResponse.SpinWaveExactHPRing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# MR-09 · Exact one-particle spectral gap of the Holstein–Primakoff ring

For a ferromagnetic physical ring, the exact shifted Hamiltonian has, on
embedded one-particle amplitudes, precisely the cosine Fourier energies.
The uniform mode is the sole zero label. Comparing reflected momenta on
`[0,π]` gives the smallest positive energy at the first nonzero mode.
The checked small-wavevector limit gives the exact inverse-square scaling
with the number of sites. We use the same bond-once `−2J` convention as the
exact Hamiltonian and restrict the spectrum throughout to one particle.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open SecondQuantization.Bosonic Filter
open scoped Topology

noncomputable section

/-- The first positive Fourier energy of a ferromagnetic physical ring. -/
def exactHPOneParticleGap (N : ℕ) (J : ℝ) (twiceSpin : ℕ) : ℝ :=
  2 * (J * twiceSpin) * (1 - Real.cos (2 * Real.pi / N))

/-- The complex point spectrum on embedded one-particle amplitudes consists
exactly of the real cosine Fourier energies. -/
theorem exactHP_oneParticle_eigenvalue_iff {N : ℕ} [NeZero N] (hN : 2 < N)
    (J : ℝ) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (eigenvalue : ℂ) :
    (∃ v : EuclideanSpace ℂ (ZMod N), v ≠ 0 ∧
      exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
        eigenvalue • oneParticleEmbedding v) ↔
      ∃ q : ZMod N, eigenvalue = (ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) q : ℂ) := by
  sorry

/-- Only the uniform Fourier label has zero energy, and the first nonzero
label gives the attained smallest positive exact one-particle energy. -/
theorem exactHP_oneParticle_spectral_gap {N : ℕ} [NeZero N] (hN : 2 < N)
    (J : ℝ) (hJ : 0 < J) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) :
    (∀ q : ZMod N, ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) q = 0 ↔ q = 0) ∧
    0 < exactHPOneParticleGap N J twiceSpin ∧
    (∃ v : EuclideanSpace ℂ (ZMod N), v ≠ 0 ∧
      exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
        (exactHPOneParticleGap N J twiceSpin : ℂ) • oneParticleEmbedding v) ∧
    ∀ (E : ℝ) (v : EuclideanSpace ℂ (ZMod N)), 0 < E → v ≠ 0 →
      exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
        (E : ℂ) • oneParticleEmbedding v → exactHPOneParticleGap N J twiceSpin ≤ E := by
  sorry

/-- Along rings of size `n+3`, the exact one-particle gap is asymptotic to
`J (2S) (2π)² / (n+3)²`. -/
theorem exactHP_oneParticle_spectral_gap_scaling (J : ℝ) (twiceSpin : ℕ) :
    Tendsto (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ 2 * exactHPOneParticleGap (n + 3) J twiceSpin)
      atTop (𝓝 (J * twiceSpin * (2 * Real.pi) ^ 2)) := by
  sorry

end
end Coelestis.MaterialsResponse
