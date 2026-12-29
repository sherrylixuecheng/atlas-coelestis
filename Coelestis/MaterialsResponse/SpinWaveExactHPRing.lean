import LeanCondensedMatter.Models.HolsteinPrimakoff
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnonFourier
import LeanCondensedMatter.Models.Heisenberg.SpinWaveSpectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

private lemma hp_single_occupation {Mode : Type*} [DecidableEq Mode] (k i : Mode) :
    singleOccupation k i = if k = i then 1 else 0 := by
  simp [singleOccupation, Finsupp.single_apply]

private lemma hp_exact_hop_oneParticle {Mode : Type*} (twiceSpin : ℕ) (i j k : Mode) :
    (spinMinus 1 twiceSpin i).comp (spinPlus 1 twiceSpin j) (basisState (singleOccupation k)) =
      (twiceSpin : ℂ) • ((create i).comp (annihilate j) (basisState (singleOccupation k))) := by
  classical
  simp only [LinearMap.comp_apply]
  by_cases h : k = j
  · subst k
    have hOne : singleOccupation j j = 1 := by simp [hp_single_occupation]
    have hVac : removeOccupation j (singleOccupation j) = vacuum := by
      simpa [createOccupation, vacuum] using removeOccupation_createOccupation j (vacuum : Occupation Mode)
    rw [spinPlus_basisState, annihilate_basisState_eq, hOne, hVac]
    simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, one_smul,
      Nat.sub_self, Nat.cast_zero, sub_zero, map_smul]
    rw [spinMinus_basisState, create_basisState_eq]
    simp only [vacuum, Finsupp.zero_apply, Nat.cast_zero, zero_add, sub_zero,
      Real.sqrt_one, Complex.ofReal_one, one_mul, one_smul, smul_smul]
    have hSquare : (Real.sqrt (twiceSpin : ℝ) : ℂ) ^ 2 = twiceSpin := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg twiceSpin : (0 : ℝ) ≤ twiceSpin)
    rw [← pow_two, hSquare]
  · have hZero : singleOccupation k j = 0 := by simp [hp_single_occupation, h]
    simp [spinPlus_basisState_of_zero 1 twiceSpin j _ hZero, annihilate_basisState_of_zero hZero]

private lemma hp_exact_bond_oneParticle {Mode : Type*} (J : ℝ) (twiceSpin : ℕ)
    (i j k : Mode) (hij : i ≠ j) :
    exactHPExcitationBond J twiceSpin i j (basisState (singleOccupation k)) =
      Models.Heisenberg.QuadraticMagnon.excitationBond J twiceSpin i j
        (basisState (singleOccupation k)) := by
  let n := singleOccupation k
  let ψ := basisState n
  let s : ℂ := twiceSpin
  let Jc : ℂ := J
  let L := ((create i).comp (annihilate j)) ψ
  let R := ((create j).comp (annihilate i)) ψ
  have hProd : (n i : ℂ) * (n j : ℂ) = 0 := by
    classical
    by_cases hk : k = i
    · simp [n, hp_single_occupation, hk, hij]
    · simp [n, hp_single_occupation, hk]
  have hLong : Jc * s ^ 2 / 2 - (2 * Jc) * ((s / 2 - n j) * (s / 2 - n i)) =
      (Jc * s) * ((n i : ℂ) + n j) := by
    calc
      _ = (Jc * s) * ((n i : ℂ) + n j) - 2 * Jc * ((n i : ℂ) * n j) := by ring
      _ = _ := by rw [hProd, mul_zero, sub_zero]
  have hZ : (spinZ 1 twiceSpin i).comp (spinZ 1 twiceSpin j) ψ =
      ((s / 2 - n j) * (s / 2 - n i)) • ψ := by
    change spinZ 1 twiceSpin i (spinZ 1 twiceSpin j (basisState n)) = _
    rw [spinZ_basisState, map_smul, spinZ_basisState, smul_smul]
    simp [s, ψ]
  have hHopL : (spinMinus 1 twiceSpin i).comp (spinPlus 1 twiceSpin j) ψ = s • L :=
    hp_exact_hop_oneParticle twiceSpin i j k
  have hHopR : (spinMinus 1 twiceSpin j).comp (spinPlus 1 twiceSpin i) ψ = s • R :=
    hp_exact_hop_oneParticle twiceSpin j i k
  have hNum (l : Mode) : numberOperator l ψ = (n l : ℂ) • ψ := numberOperator_basisState l n
  change exactHPExcitationBond J twiceSpin i j ψ =
    Models.Heisenberg.QuadraticMagnon.excitationBond J twiceSpin i j ψ
  simp only [exactHPExcitationBond, Models.Heisenberg.QuadraticMagnon.excitationBond,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    hZ, hHopL, hHopR, hNum]
  change _ = (Jc * s) • ((n i : ℂ) • ψ + (n j : ℂ) • ψ - L - R)
  calc
    _ = (Jc * s ^ 2 / 2 - (2 * Jc) * ((s / 2 - n j) * (s / 2 - n i))) • ψ -
        (Jc * s) • L - (Jc * s) • R := by
          change (Jc * s ^ 2 / 2) • ψ - (2 * Jc) •
            (((s / 2 - n j) * (s / 2 - n i)) • ψ + (1 / 2 : ℂ) • (s • L + s • R)) = _
          module
    _ = _ := by
      rw [hLong]
      module

/-- Every embedded one-boson amplitude is physical and the exact and quadratic
excitation operators have the same action on it. -/
theorem exactHPExcitationHamiltonian_oneParticle {N : ℕ} [NeZero N] (hN : 2 < N)
    (J : ℝ) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (v : EuclideanSpace ℂ (ZMod N)) :
    exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
      Models.Heisenberg.QuadraticMagnon.excitationHamiltonian J twiceSpin (oneParticleEmbedding v) ∧
    ∀ i, oneParticleEmbedding v ∈ physicalSubspace twiceSpin i := by
  classical
  have : Fact (1 < N) := ⟨by omega⟩
  have hStep (i : ZMod N) : i ≠ i + 1 := by
    exact fun h => one_ne_zero (add_left_cancel (by simpa using h.symm : i + 1 = i + 0))
  have hBasis (k : ZMod N) :
      exactHPExcitationHamiltonian J twiceSpin (basisState (singleOccupation k)) =
        Models.Heisenberg.QuadraticMagnon.excitationHamiltonian J twiceSpin
          (basisState (singleOccupation k)) := by
    simp only [exactHPExcitationHamiltonian, Models.Heisenberg.QuadraticMagnon.excitationHamiltonian,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hp_exact_bond_oneParticle J twiceSpin i (i + 1) k (hStep i)
  have hv : oneParticleEmbedding v = ∑ k, v k • basisState (singleOccupation k) := rfl
  constructor
  · simp only [hv, map_sum, map_smul, hBasis]
  · intro i
    rw [hv]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    apply Finsupp.single_mem_supported ℂ 1
    change singleOccupation k i ≤ twiceSpin
    rw [hp_single_occupation]
    split_ifs <;> omega

/-- The exact shifted Hamiltonian has the checked one-particle Fourier eigenstates
and the Heisenberg cosine dispersion at the allowed wavevectors. -/
theorem exactHPExcitationHamiltonian_fourierMode {N : ℕ} [NeZero N] (hN : 2 < N)
    (J a : ℝ) (ha : a ≠ 0) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (q : ZMod N) :
    let ψ := oneParticleEmbedding (ZMod.fourierBasis q)
    ψ ≠ 0 ∧
      exactHPExcitationHamiltonian J twiceSpin ψ =
        (Models.Heisenberg.dispersion (J * twiceSpin) a (Models.Heisenberg.wavevector a q) : ℂ) • ψ := by
  dsimp only
  constructor
  · intro h
    apply (ZMod.fourierBasis (N := N)).orthonormal.ne_zero q
    exact oneParticleEmbedding_injective (h.trans oneParticleEmbedding.map_zero.symm)
  · rw [(exactHPExcitationHamiltonian_oneParticle hN J twiceSpin hSpin (ZMod.fourierBasis q)).1,
      Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_oneParticle_fourierBasis,
      Models.Heisenberg.dispersion_wavevector _ _ ha]

end
end Coelestis.MaterialsResponse
