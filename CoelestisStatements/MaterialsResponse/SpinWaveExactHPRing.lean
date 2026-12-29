import LeanCondensedMatter.Models.HolsteinPrimakoff
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnonFourier
import LeanCondensedMatter.Models.Heisenberg.SpinWaveSpectrum

/-!
# MR-09 · Exact Holstein–Primakoff single magnons on a periodic ring

For a ring of at least three sites and positive integer `twiceSpin = 2S`, the
exact Holstein–Primakoff Heisenberg Hamiltonian restricted to the one-particle
sector equals the quadratic excitation Hamiltonian after subtracting the
polarized reference. The bond-once exchange convention is `H = −2J Σ Sᵢ·Sᵢ₊₁`
with dimensionless spin operators. On an occupied-to-empty bond the two
exact transverse factors multiply to `2S`; the longitudinal occupation
product vanishes. The checked Fourier modes then give the exact single-magnon
dispersion. The claim concerns only the one-particle sector.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open SecondQuantization.Bosonic Models.HolsteinPrimakoff
open scoped BigOperators

noncomputable section

/-- One exact Holstein–Primakoff bond, shifted by its polarized energy `−2JS²`. -/
def exactHPExcitationBond {Mode : Type*} (J : ℝ) (twiceSpin : ℕ) (i j : Mode) :
    Module.End ℂ (FockSpace Mode) :=
  ((J : ℂ) * (twiceSpin : ℂ) ^ 2 / 2) • LinearMap.id -
    (2 * (J : ℂ)) • ((spinZ 1 twiceSpin i).comp (spinZ 1 twiceSpin j) +
      (1 / 2 : ℂ) • ((spinMinus 1 twiceSpin i).comp (spinPlus 1 twiceSpin j) +
        (spinMinus 1 twiceSpin j).comp (spinPlus 1 twiceSpin i)))

/-- The exact zero-field, polarized-reference-shifted Hamiltonian, summed over
one orientation of the periodic nearest-neighbor bonds. -/
def exactHPExcitationHamiltonian {N : ℕ} [NeZero N] (J : ℝ) (twiceSpin : ℕ) :
    Module.End ℂ (FockSpace (ZMod N)) :=
  ∑ i : ZMod N, exactHPExcitationBond J twiceSpin i (i + 1)

/-- Every embedded one-boson amplitude is physical and the exact and quadratic
excitation operators have the same action on it. -/
theorem exactHPExcitationHamiltonian_oneParticle {N : ℕ} [NeZero N] (hN : 2 < N)
    (J : ℝ) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (v : EuclideanSpace ℂ (ZMod N)) :
    exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
      Models.Heisenberg.QuadraticMagnon.excitationHamiltonian J twiceSpin (oneParticleEmbedding v) ∧
    ∀ i, oneParticleEmbedding v ∈ physicalSubspace twiceSpin i := by
  sorry

/-- The exact shifted Hamiltonian has the checked one-particle Fourier eigenstates
and the Heisenberg cosine dispersion at the allowed wavevectors. -/
theorem exactHPExcitationHamiltonian_fourierMode {N : ℕ} [NeZero N] (hN : 2 < N)
    (J a : ℝ) (ha : a ≠ 0) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (q : ZMod N) :
    let ψ := oneParticleEmbedding (ZMod.fourierBasis q)
    ψ ≠ 0 ∧
      exactHPExcitationHamiltonian J twiceSpin ψ =
        (Models.Heisenberg.dispersion (J * twiceSpin) a (Models.Heisenberg.wavevector a q) : ℂ) • ψ := by
  sorry

end
end Coelestis.MaterialsResponse
