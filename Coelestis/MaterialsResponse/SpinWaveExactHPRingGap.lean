import Coelestis.MaterialsResponse.SpinWaveExactHPRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

private lemma hp_fourier_coordinate {N : ℕ} [NeZero N] (w : ℝ)
    (v : EuclideanSpace ℂ (ZMod N)) (q : ZMod N) :
    (ZMod.fourierBasis (N := N)).toBasis.repr (ZMod.cyclicLaplacian w v) q =
      (ZMod.cyclicLaplacianEigenvalue w q : ℂ) * (ZMod.fourierBasis (N := N)).toBasis.repr v q := by
  classical
  let b := (ZMod.fourierBasis (N := N)).toBasis
  have hDiag (r : ZMod N) : ZMod.cyclicLaplacian w (b r) =
      (ZMod.cyclicLaplacianEigenvalue w r : ℂ) • b r := ZMod.cyclicLaplacian_fourierBasis w r
  change b.repr (ZMod.cyclicLaplacian w v) q = _
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, hDiag, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q), mul_comm]

private lemma hp_gap_eq_first_mode {N : ℕ} [NeZero N] (hN : 2 < N) (J : ℝ) (twiceSpin : ℕ) :
    exactHPOneParticleGap N J twiceSpin = ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) (1 : ZMod N) := by
  have hOne : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  rw [exactHPOneParticleGap, ZMod.cyclicLaplacianEigenvalue, hOne, Nat.cast_one, mul_one_div]

private lemma hp_gap_le_mode {N : ℕ} [NeZero N] (hN : 2 < N) (J : ℝ) (hJ : 0 ≤ J)
    (twiceSpin : ℕ) (q : ZMod N) (hq : q ≠ 0) :
    exactHPOneParticleGap N J twiceSpin ≤ ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) q := by
  let m : ℝ := q.val
  let θ : ℝ := 2 * Real.pi * (m / N)
  let δ : ℝ := 2 * Real.pi / N
  have hmLower : 1 ≤ m := by
    change 1 ≤ (q.val : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero q).not.mpr hq)
  have hmUpper : m + 1 ≤ N := by
    change (q.val : ℝ) + 1 ≤ (N : ℝ)
    exact_mod_cast (show q.val + 1 ≤ N from q.val_lt)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hNLower : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hδPos : 0 ≤ δ := by dsimp [δ]; positivity
  have hδUpper : δ ≤ Real.pi := by
    exact (div_le_iff₀ hNPos).mpr (by nlinarith [Real.pi_pos])
  have hδθ : δ ≤ θ := by
    change 2 * Real.pi / N ≤ 2 * Real.pi * (m / N)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNPos.le
  have hδReflected : δ ≤ 2 * Real.pi - θ := by
    have hShift : 1 / (N : ℝ) ≤ 1 - m / N := by
      have h := (div_le_div_iff_of_pos_right hNPos).mpr hmUpper
      rw [add_div, div_self hNPos.ne'] at h
      linarith
    calc
      δ = 2 * Real.pi * (1 / N) := (mul_one_div _ _).symm
      _ ≤ 2 * Real.pi * (1 - m / N) := mul_le_mul_of_nonneg_left hShift (by positivity)
      _ = 2 * Real.pi - θ := by simp [θ, mul_sub]
  have hCos : Real.cos θ ≤ Real.cos δ := by
    by_cases hHalf : θ ≤ Real.pi
    · exact Real.antitoneOn_cos ⟨hδPos, hδUpper⟩ ⟨hδPos.trans hδθ, hHalf⟩ hδθ
    · rw [← Real.cos_two_pi_sub θ]
      exact Real.antitoneOn_cos ⟨hδPos, hδUpper⟩
        ⟨hδPos.trans hδReflected, by linarith⟩ hδReflected
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hCos 1) (by positivity)

/-- The complex point spectrum on embedded one-particle amplitudes consists
exactly of the real cosine Fourier energies. -/
theorem exactHP_oneParticle_eigenvalue_iff {N : ℕ} [NeZero N] (hN : 2 < N)
    (J : ℝ) (twiceSpin : ℕ) (hSpin : 0 < twiceSpin) (eigenvalue : ℂ) :
    (∃ v : EuclideanSpace ℂ (ZMod N), v ≠ 0 ∧
      exactHPExcitationHamiltonian J twiceSpin (oneParticleEmbedding v) =
        eigenvalue • oneParticleEmbedding v) ↔
      ∃ q : ZMod N, eigenvalue = (ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) q : ℂ) := by
  constructor
  · rintro ⟨v, hv, hEig⟩
    let w : ℝ := J * twiceSpin
    let b := (ZMod.fourierBasis (N := N)).toBasis
    have hQuadratic := LinearMap.congr_fun
      (Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_comp_oneParticleEmbedding (N := N)
        J twiceSpin) v
    have hLap : ZMod.cyclicLaplacian w v = eigenvalue • v := by
      apply oneParticleEmbedding_injective
      rw [map_smul]
      exact hQuadratic.symm.trans
        (((exactHPExcitationHamiltonian_oneParticle hN J twiceSpin hSpin v).1).symm.trans hEig)
    have hCoordinate : ∃ q : ZMod N, b.repr v q ≠ 0 := by
      by_contra! hAll
      apply hv
      apply b.repr.injective
      ext q
      simp [hAll q]
    obtain ⟨q, hq⟩ := hCoordinate
    have hEval := congrArg (fun z => b.repr z q) hLap
    change b.repr (ZMod.cyclicLaplacian w v) q = b.repr (eigenvalue • v) q at hEval
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hEval
    have hFourier := hp_fourier_coordinate w v q
    change b.repr (ZMod.cyclicLaplacian w v) q =
      (ZMod.cyclicLaplacianEigenvalue w q : ℂ) * b.repr v q at hFourier
    rw [hFourier] at hEval
    exact ⟨q, (mul_right_cancel₀ hq hEval).symm⟩
  · rintro ⟨q, rfl⟩
    let v := ZMod.fourierBasis (N := N) q
    have hMode := exactHPExcitationHamiltonian_fourierMode hN J 1 one_ne_zero twiceSpin hSpin q
    dsimp only at hMode
    rw [Models.Heisenberg.dispersion_wavevector _ _ one_ne_zero] at hMode
    exact ⟨v, (ZMod.fourierBasis (N := N)).orthonormal.ne_zero q, hMode.2⟩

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
  have hw : 0 < J * (twiceSpin : ℝ) := mul_pos hJ (Nat.cast_pos.mpr hSpin)
  have hFirst := hp_gap_eq_first_mode hN J twiceSpin
  have : Fact (1 < N) := ⟨by omega⟩
  refine ⟨fun q => ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hq
      exact (ZMod.cyclicLaplacianEigenvalue_pos _ hw q hq).ne' h
    · rintro rfl
      exact ZMod.cyclicLaplacianEigenvalue_zero _
  · rw [hFirst]
    exact ZMod.cyclicLaplacianEigenvalue_pos _ hw 1 one_ne_zero
  · apply (exactHP_oneParticle_eigenvalue_iff hN J twiceSpin hSpin _).mpr
    exact ⟨1, congrArg (fun E : ℝ => (E : ℂ)) hFirst⟩
  · intro E v hE hv hEigen
    obtain ⟨q, hq⟩ := (exactHP_oneParticle_eigenvalue_iff hN J twiceSpin hSpin _).mp ⟨v, hv, hEigen⟩
    have hVal : E = ZMod.cyclicLaplacianEigenvalue (J * twiceSpin) q := Complex.ofReal_injective hq
    have hNonzero : q ≠ 0 := by
      rintro rfl
      rw [ZMod.cyclicLaplacianEigenvalue_zero] at hVal
      exact hE.ne' hVal
    rw [hVal]
    exact hp_gap_le_mode hN J hJ.le twiceSpin q hNonzero

/-- Along rings of size `n+3`, the exact one-particle gap is asymptotic to
`J (2S) (2π)² / (n+3)²`. -/
theorem exactHP_oneParticle_spectral_gap_scaling (J : ℝ) (twiceSpin : ℕ) :
    Tendsto (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ 2 * exactHPOneParticleGap (n + 3) J twiceSpin)
      atTop (𝓝 (J * twiceSpin * (2 * Real.pi) ^ 2)) := by
  let d (n : ℕ) : ℝ := 2 * Real.pi / ((n + 3 : ℕ) : ℝ)
  have hN : Tendsto (fun n : ℕ => ((n + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hd : Tendsto d atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hN.const_div_atTop _, Filter.Eventually.of_forall fun n => by
      change d n ≠ 0
      dsimp [d]
      positivity⟩
  have hSmall := ((Models.Heisenberg.tendsto_dispersion_div_sq (J * twiceSpin) 1 one_pos).comp hd).mul_const
    ((2 * Real.pi) ^ 2)
  simp only [Function.comp_apply, one_pow, mul_one] at hSmall
  refine hSmall.congr' (Filter.Eventually.of_forall fun n => ?_)
  have hn : (((n + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold exactHPOneParticleGap Models.Heisenberg.dispersion d
  rw [one_mul]
  field_simp

end
end Coelestis.MaterialsResponse
