import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import QuantumInfo.Entropy.Relative
import ToMathlib.Analysis.InnerProductSpace.VonNeumannEntropy

/-!
# Von Neumann entropy from the matrix spectrum (QI-01)

Theory: the von Neumann entropy `S(ρ) = -Σ λ log λ` of a finite-dimensional density matrix,
summed over its eigenvalues with the convention `0 log 0 = 0`.

Setting and assumptions: `ρ` is a complex `d × d` matrix. The entropy is defined for any
Hermitian `ρ` from Mathlib's eigenvalue function `Matrix.IsHermitian.eigenvalues` and
`Real.negMulLog`. The density-matrix assumptions are explicit hypotheses of each theorem:
positive semidefiniteness `ρ.PosSemidef` and unit trace `ρ.trace = 1`. A unitary is an element
of `Matrix.unitaryGroup (Fin d) ℂ`. No lower bound on `d` is assumed: unit trace forces `d ≥ 1`.

Version: one entropy definition on matrices carrying three of the textbook properties,
`0 ≤ S(ρ)`, `S(ρ) ≤ log d` and `S(U ρ U*) = S(ρ)`.

Proof sketch: unit trace makes the nonnegative eigenvalues sum to one, so each lies in `[0, 1]`
and every term is nonnegative. For the dimension bound, `negMulLog (λ d) ≤ 1 - λ d` and the
product rule for `negMulLog` give `d·(-λ log λ) ≤ 1 - λ d + λ d log d`; summing uses
`Σ λ = 1`. Conjugation by a unitary preserves the characteristic polynomial, and Mathlib's
eigenvalue function is determined by it, so the eigenvalue functions coincide.

Not covered in this first part: concavity, vanishing on pure states and the bridges to the
Physlib (`Sᵥₙ`) and AxQMLib definitions; these are appended below. Infinite-dimensional states
are not covered.

Catalogue parent: QI-01. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix
open scoped ComplexOrder

/-- Von Neumann entropy of a Hermitian matrix: `-Σ λᵢ log λᵢ` over its eigenvalues,
with `0 log 0 = 0` through `Real.negMulLog`. -/
noncomputable def spectralVonNeumannEntropy {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

/-- Unit trace makes the eigenvalues sum to one. -/
private lemma sum_eigenvalues_eq_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hTrace : ρ.trace = 1) : ∑ i, hρ.eigenvalues i = 1 := by
  apply RCLike.ofReal_injective (K := ℂ)
  simpa only [RCLike.ofReal_sum, RCLike.ofReal_one] using
    hρ.trace_eq_sum_eigenvalues.symm.trans hTrace

/-- The von Neumann entropy of a density matrix is nonnegative. -/
theorem spectralVonNeumannEntropy_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hPSD : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    0 ≤ spectralVonNeumannEntropy hρ := by
  have hSum := sum_eigenvalues_eq_one hρ hTrace
  have hNonneg : ∀ i, 0 ≤ hρ.eigenvalues i := fun i => hPSD.eigenvalues_nonneg i
  unfold spectralVonNeumannEntropy
  refine Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hNonneg i) ?_)
  calc hρ.eigenvalues i ≤ ∑ j, hρ.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
    _ = 1 := hSum

/-- The von Neumann entropy of a `d`-dimensional density matrix is at most `log d`. -/
theorem spectralVonNeumannEntropy_le_log_dim {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hPSD : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    spectralVonNeumannEntropy hρ ≤ Real.log d := by
  have hSum := sum_eigenvalues_eq_one hρ hTrace
  have hNonneg : ∀ i, 0 ≤ hρ.eigenvalues i := fun i => hPSD.eigenvalues_nonneg i
  have hDimPos : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with hZero | hPos
    · subst hZero
      simp at hSum
    · exact_mod_cast hPos
  -- Pointwise Gibbs-type bound, multiplied by `d`.
  have hPoint : ∀ i, (d : ℝ) * Real.negMulLog (hρ.eigenvalues i) ≤
      1 - hρ.eigenvalues i * d + hρ.eigenvalues i * d * Real.log d := by
    intro i
    have hLe := Real.negMulLog_le_one_sub_self (mul_nonneg (hNonneg i) hDimPos.le)
    rw [Real.negMulLog_mul] at hLe
    have hD : Real.negMulLog (d : ℝ) = -(d : ℝ) * Real.log d := rfl
    rw [hD] at hLe
    linarith
  have hOnes : ∑ _i : Fin d, (1 : ℝ) = d := by simp
  have hLin : ∑ i, hρ.eigenvalues i * (d : ℝ) = (∑ i, hρ.eigenvalues i) * d := by
    rw [Finset.sum_mul]
  have hLog : ∑ i, hρ.eigenvalues i * (d : ℝ) * Real.log d =
      (∑ i, hρ.eigenvalues i) * d * Real.log d := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have hTotal : (d : ℝ) * spectralVonNeumannEntropy hρ ≤ (d : ℝ) * Real.log d := by
    calc (d : ℝ) * spectralVonNeumannEntropy hρ
        = ∑ i, (d : ℝ) * Real.negMulLog (hρ.eigenvalues i) := by
          rw [spectralVonNeumannEntropy, Finset.mul_sum]
      _ ≤ ∑ i, (1 - hρ.eigenvalues i * d + hρ.eigenvalues i * d * Real.log d) :=
          Finset.sum_le_sum (fun i _ => hPoint i)
      _ = (d : ℝ) * Real.log d := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hOnes, hLin, hLog, hSum]
          ring
  exact le_of_mul_le_mul_left hTotal hDimPos

/-- Unitary invariance: conjugating by a unitary leaves the von Neumann entropy unchanged.
The eigenvalue functions of `ρ` and `U ρ U*` are in fact equal. -/
theorem spectralVonNeumannEntropy_unitary_conj {d : ℕ} {ρ U : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hUnitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hConj : (U * ρ * star U).IsHermitian) :
    spectralVonNeumannEntropy hConj = spectralVonNeumannEntropy hρ := by
  have hStarMul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUnitary
  have hCharpoly : (U * ρ * star U).charpoly = ρ.charpoly := by
    calc (U * ρ * star U).charpoly = (U * (ρ * star U)).charpoly := by rw [mul_assoc]
      _ = (ρ * star U * U).charpoly := Matrix.charpoly_mul_comm U (ρ * star U)
      _ = ρ.charpoly := by rw [mul_assoc, hStarMul, mul_one]
  have hEigen : hConj.eigenvalues = hρ.eigenvalues :=
    (hConj.eigenvalues_eq_eigenvalues_iff hρ).mpr hCharpoly
  unfold spectralVonNeumannEntropy
  rw [hEigen]

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Restoring QI-01: concavity for every mixture and one entropy across three libraries

Theory: the von Neumann entropy `S(ρ) = -Tr ρ log ρ` of a finite-dimensional density matrix is
concave on all finite mixtures, `Σ pᵢ S(ρᵢ) ≤ S(Σ pᵢ ρᵢ)`, with no rank condition, and the three
library definitions agree, so one definition carries all five textbook properties.

Setting: density matrices are Physlib `MState (Fin d)` or, on the matrix side, complex `d × d`
matrices with `PosSemidef` and unit trace as explicit hypotheses. Mixture weights are `pᵢ ≥ 0`
(and `Σ pᵢ = 1` where the mixture must itself be a state).

Bridges: `spectralVonNeumannEntropy ρ.M.H = Sᵥₙ ρ` (both are `Σ negMulLog` of Mathlib's
eigenvalues), and AxQMLib's `ContinuousLinearMap.vonNeumannEntropy` of `toEuclideanCLM ρ` equals the
spectral entropy (AxQMLib's eigenvalues are those of `toEuclideanLin ρ`, reindexed).

Proof sketch (concavity): if `pᵢ > 0` then `ker σ ≤ ker ρᵢ` for the mixture `σ` (Physlib
`HermitianMat.ker_sum`), so Physlib's support-condition Klein inequality
`inner_log_sub_log_nonneg` gives `S(ρᵢ) ≤ -⟪ρᵢ, log σ⟫`. Weighting by `pᵢ`, summing, and using
linearity of the inner product, the right side becomes `-⟪σ, log σ⟫ = S(σ)`. Unitary invariance of
`Sᵥₙ` and pure-state vanishing of the spectral entropy follow through the bridges.

Not covered: infinite-dimensional states. Catalogue parent: QI-01.
-/

open scoped InnerProductSpace RealInnerProductSpace

/-- Bridge to Physlib: the spectral entropy of a state's matrix is Physlib's `Sᵥₙ`. -/
theorem spectralVonNeumannEntropy_eq_Sᵥₙ {d : ℕ} (ρ : MState (Fin d)) :
    spectralVonNeumannEntropy ρ.M.H = Sᵥₙ ρ := by
  simp [spectralVonNeumannEntropy, Sᵥₙ, Hₛ, H₁, MState.spectrum, ProbDistribution.mk']

/-- Bridge to AxQMLib: the operator entropy of `toEuclideanCLM ρ` is the spectral entropy. -/
theorem vonNeumannEntropy_toEuclideanCLM_eq_spectral {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ρ).vonNeumannEntropy =
      spectralVonNeumannEntropy hρ := by
  have hSym : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ρ).toLinearMap.IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ
  rw [ContinuousLinearMap.vonNeumannEntropy_eq_entropy_eigenvalues_of_finrank_eq hSym
    finrank_euclideanSpace, Real.entropy_eq, spectralVonNeumannEntropy]
  have hEig : (fun i => hSym.eigenvalues finrank_euclideanSpace i) = hρ.eigenvalues₀ := by
    unfold Matrix.IsHermitian.eigenvalues₀
    congr 1
  calc ∑ i, Real.negMulLog (hSym.eigenvalues finrank_euclideanSpace i)
      = ∑ i, Real.negMulLog (hρ.eigenvalues₀ i) :=
        Finset.sum_congr rfl (fun i _ => by rw [← congrFun hEig i])
    _ = _ := (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun j => Real.negMulLog (hρ.eigenvalues₀ j))).symm

/-- Concavity of the von Neumann entropy for every finite mixture of density matrices. -/
theorem Sᵥₙ_mixture_concave {d : Type*} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (ρ : ι → MState d) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (σ : MState d)
    (hMix : σ.M = ∑ i, p i • (ρ i).M) :
    ∑ i, p i * Sᵥₙ (ρ i) ≤ Sᵥₙ σ := by
  have hTerm : ∀ i, p i * Sᵥₙ (ρ i) ≤ -(p i * ⟪(ρ i).M, σ.M.log⟫) := by
    intro i
    rcases (hp i).eq_or_lt with hZero | hPos
    · rw [← hZero]; simp
    have hKer : σ.M.ker ≤ (ρ i).M.ker := by
      rw [hMix, HermitianMat.ker_sum _ (fun j => smul_nonneg (hp j) (ρ j).nonneg)]
      exact (iInf_le _ i).trans_eq (HermitianMat.ker_pos_smul _ hPos.ne')
    have hKlein := inner_log_sub_log_nonneg (ρ := ρ i) (σ := σ) hKer
    rw [inner_sub_right, real_inner_comm] at hKlein
    have hS := Sᵥₙ_eq_neg_trace_log (ρ i)
    have := mul_le_mul_of_nonneg_left (show Sᵥₙ (ρ i) ≤ -⟪(ρ i).M, σ.M.log⟫ by linarith) (hp i)
    linarith
  calc ∑ i, p i * Sᵥₙ (ρ i) ≤ ∑ i, -(p i * ⟪(ρ i).M, σ.M.log⟫) :=
        Finset.sum_le_sum (fun i _ => hTerm i)
    _ = -⟪σ.M, σ.M.log⟫ := by
        rw [Finset.sum_neg_distrib, hMix, sum_inner]
        simp only [real_inner_smul_left]
    _ = Sᵥₙ σ := by rw [Sᵥₙ_eq_neg_trace_log, real_inner_comm]


/-- Equal matrices have equal spectral entropies, whatever Hermitian proofs are supplied. -/
private lemma spectral_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralVonNeumannEntropy hA = spectralVonNeumannEntropy hB := by
  subst hAB; rfl

/-- A positive semidefinite unit-trace matrix is the matrix of a Physlib state. -/
private lemma exists_mstate {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hPSD : A.PosSemidef)
    (hTrace : A.trace = 1) : ∃ σ : MState (Fin d), σ.M.mat = A := by
  let M : HermitianMat (Fin d) ℂ := ⟨A, hPSD.isHermitian⟩
  have hM : M.mat = A := rfl
  refine ⟨⟨M, HermitianMat.zero_le_iff.mpr hPSD, ?_⟩, rfl⟩
  rw [HermitianMat.trace_eq_re_trace, hM, hTrace]
  simp

/-- Unitary invariance of Physlib's `Sᵥₙ`: if `σ = U ρ U*` with `U` unitary then
`Sᵥₙ σ = Sᵥₙ ρ`. -/
theorem Sᵥₙ_unitary_conj {d : ℕ} (ρ σ : MState (Fin d)) {U : Matrix (Fin d) (Fin d) ℂ}
    (hUnitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hConj : σ.M.mat = U * ρ.M.mat * star U) : Sᵥₙ σ = Sᵥₙ ρ := by
  rw [← spectralVonNeumannEntropy_eq_Sᵥₙ, ← spectralVonNeumannEntropy_eq_Sᵥₙ,
    spectral_congr hConj σ.M.H (hConj ▸ σ.M.H)]
  exact spectralVonNeumannEntropy_unitary_conj ρ.M.H hUnitary _

/-- A pure state has zero spectral entropy. -/
theorem spectralVonNeumannEntropy_pure {d : ℕ} (ψ : Ket (Fin d)) :
    spectralVonNeumannEntropy (MState.pure ψ).M.H = 0 := by
  rw [spectralVonNeumannEntropy_eq_Sᵥₙ, Sᵥₙ_of_pure_zero]

/-- Concavity of the spectral entropy for every finite mixture of density matrices,
including rank-deficient ones. -/
theorem spectralVonNeumannEntropy_concave {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ) (hHerm : ∀ i, (ρ i).IsHermitian)
    (hPSD : ∀ i, (ρ i).PosSemidef) (hTrace : ∀ i, (ρ i).trace = 1)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1)
    (hMix : (∑ i, p i • ρ i).IsHermitian) :
    ∑ i, p i * spectralVonNeumannEntropy (hHerm i) ≤ spectralVonNeumannEntropy hMix := by
  have hMixPSD : (∑ i, p i • ρ i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => (hPSD i).smul (hp i))
  have hMixTrace : (∑ i, p i • ρ i).trace = 1 := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, hTrace, Complex.real_smul, mul_one]
    exact_mod_cast hSum
  obtain ⟨σ, hσ⟩ := exists_mstate hMixPSD hMixTrace
  choose ρ' hρ' using fun i => exists_mstate (hPSD i) (hTrace i)
  have hEach : ∀ i, spectralVonNeumannEntropy (hHerm i) = Sᵥₙ (ρ' i) := fun i => by
    rw [← spectralVonNeumannEntropy_eq_Sᵥₙ, spectral_congr (hρ' i).symm]
  rw [spectral_congr hσ.symm hMix σ.M.H, spectralVonNeumannEntropy_eq_Sᵥₙ]
  simp only [hEach]
  refine Sᵥₙ_mixture_concave ρ' p hp σ ?_
  ext1
  rw [hσ, HermitianMat.mat_finset_sum]
  simp only [HermitianMat.mat_smul, hρ']

/-- Concavity of AxQMLib's operator entropy on matrix density operators, without the
positive-eigenvalue hypothesis of `vonNeumannEntropy_convex_combination_le`. -/
theorem vonNeumannEntropy_toEuclideanCLM_concave {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ)
    (hPSD : ∀ i, (ρ i).PosSemidef) (hTrace : ∀ i, (ρ i).trace = 1)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1) :
    ∑ i, p i * (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ i)).vonNeumannEntropy ≤
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (∑ i, p i • ρ i)).vonNeumannEntropy := by
  have hMix : (∑ i, p i • ρ i).IsHermitian :=
    (Matrix.posSemidef_sum _ (fun i _ => (hPSD i).smul (hp i))).isHermitian
  simp only [vonNeumannEntropy_toEuclideanCLM_eq_spectral (hPSD _).isHermitian,
    vonNeumannEntropy_toEuclideanCLM_eq_spectral hMix]
  exact spectralVonNeumannEntropy_concave ρ (fun i => (hPSD i).isHermitian) hPSD hTrace p hp
    hSum hMix

end Coelestis.QuantumInformation
