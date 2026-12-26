import Coelestis.QuantumInformation.SpectralVonNeumannEntropy
import Mathlib.Analysis.Convex.Jensen

/-!
# QI-01 · Concavity of the von Neumann entropy without faithfulness

Finite-dimensional complex matrices and the entropy `spectralVonNeumannEntropy`. For a positive
semidefinite `A` and a unitary `U`, the diagonal of `U* A U` is a doubly stochastic image of the
spectrum, so Jensen's inequality bounds the entropy of `A` by the entropy of that diagonal.
Evaluating a mixture in its own eigenbasis and applying Jensen once more gives concavity. The
matrices may be singular and need not commute; unit trace is not used.

Bridges to the Physlib and AxQMLib entropies are outside this file.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix
open scoped ComplexOrder

variable {d : ℕ}

private lemma spectral_factorization {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun j => (hA.eigenvalues j : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

private lemma diagonal_entry_re (Q : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ) (i : Fin d) :
    ((Q * diagonal (fun j => (w j : ℂ)) * star Q) i i).re =
      ∑ j, Complex.normSq (Q i j) * w j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma row_weight {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q * star Q = 1) (i : Fin d) :
    ∑ j, Complex.normSq (Q i j) = 1 := by
  have h := diagonal_entry_re Q (fun _ => 1) i
  have hOne : diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) = 1 := by simp
  rw [hOne, mul_one, hQ] at h
  simpa using h.symm

private lemma column_weight {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : star Q * Q = 1) (j : Fin d) :
    ∑ i, Complex.normSq (Q i j) = 1 := by
  have h := row_weight (Q := star Q) (by rwa [star_star]) j
  simpa [Matrix.star_apply] using h

/-- The entropy is at most the entropy of the diagonal in any orthonormal basis. -/
theorem spectralVonNeumannEntropy_le_diagonal {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hPSD : A.PosSemidef) (hU : U * star U = 1) (hU' : star U * U = 1) :
    spectralVonNeumannEntropy hA ≤ ∑ i, Real.negMulLog ((star U * A * U) i i).re := by
  set V : Matrix (Fin d) (Fin d) ℂ := ↑hA.eigenvectorUnitary with hV
  have hVl : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVr : V * star V = 1 := Unitary.coe_mul_star_self _
  set Q : Matrix (Fin d) (Fin d) ℂ := star U * V with hQ
  have hStarQ : star Q = star V * U := by rw [hQ, star_mul, star_star]
  have hRow : Q * star Q = 1 := by
    rw [hStarQ, hQ]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVr, mul_one, hU']
  have hCol : star Q * Q = 1 := by
    rw [hStarQ, hQ]
    calc star V * U * (star U * V) = star V * (U * star U) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, mul_one, hVl]
  have hMatrix : star U * A * U =
      Q * diagonal (fun j => (hA.eigenvalues j : ℂ)) * star Q := by
    have hSpec := spectral_factorization hA
    rw [← hV] at hSpec
    calc star U * A * U = star U * (V * diagonal (fun j => (hA.eigenvalues j : ℂ)) * star V) * U :=
          congrArg (fun M => star U * M * U) hSpec
      _ = _ := by rw [hStarQ, hQ]; simp only [Matrix.mul_assoc]
  have hJensen (i : Fin d) :
      ∑ j, Complex.normSq (Q i j) * Real.negMulLog (hA.eigenvalues j) ≤
        Real.negMulLog ((star U * A * U) i i).re := by
    rw [hMatrix, diagonal_entry_re]
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun j => Complex.normSq (Q i j)) (p := hA.eigenvalues)
      (fun j _ => Complex.normSq_nonneg _) (row_weight hRow i)
      (fun j _ => Set.mem_Ici.mpr (hPSD.eigenvalues_nonneg j))
    simpa only [smul_eq_mul] using h
  calc spectralVonNeumannEntropy hA
      = ∑ j, (∑ i, Complex.normSq (Q i j)) * Real.negMulLog (hA.eigenvalues j) := by
        unfold spectralVonNeumannEntropy
        exact Finset.sum_congr rfl fun j _ => by rw [column_weight hCol j, one_mul]
    _ = ∑ i, ∑ j, Complex.normSq (Q i j) * Real.negMulLog (hA.eigenvalues j) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hJensen i

/-- **Concavity** of the von Neumann entropy for finite mixtures of positive semidefinite matrices,
with no rank or commutation hypothesis. -/
theorem spectralVonNeumannEntropy_concave {κ : Type*} [Fintype κ] {p : κ → ℝ}
    {ρ : κ → Matrix (Fin d) (Fin d) ℂ} (hWeight : ∀ k, 0 ≤ p k) (hSum : ∑ k, p k = 1)
    (hPSD : ∀ k, (ρ k).PosSemidef) (hMix : (∑ k, (p k : ℂ) • ρ k).IsHermitian) :
    ∑ k, p k * spectralVonNeumannEntropy (hPSD k).isHermitian ≤
      spectralVonNeumannEntropy hMix := by
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hMix.eigenvectorUnitary with hUdef
  have hUl : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUr : U * star U = 1 := Unitary.coe_mul_star_self _
  have hDiag : star U * (∑ k, (p k : ℂ) • ρ k) * U =
      diagonal (fun j => (hMix.eigenvalues j : ℂ)) := by
    have hSpec := spectral_factorization hMix
    rw [← hUdef] at hSpec
    calc star U * (∑ k, (p k : ℂ) • ρ k) * U
        = star U * (U * diagonal (fun j => (hMix.eigenvalues j : ℂ)) * star U) * U :=
          congrArg (fun M => star U * M * U) hSpec
      _ = (star U * U) * diagonal (fun j => (hMix.eigenvalues j : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUl, one_mul, mul_one]
  have hEntry (i : Fin d) :
      hMix.eigenvalues i = ∑ k, p k * ((star U * ρ k * U) i i).re := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) hDiag
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
    rw [← h, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hEntryNonneg (k : κ) (i : Fin d) : 0 ≤ ((star U * ρ k * U) i i).re := by
    have h : (star U * ρ k * U).PosSemidef := (hPSD k).conjTranspose_mul_mul_same U
    exact (Complex.le_def.mp (h.diag_nonneg (i := i))).1
  calc ∑ k, p k * spectralVonNeumannEntropy (hPSD k).isHermitian
      ≤ ∑ k, p k * ∑ i, Real.negMulLog ((star U * ρ k * U) i i).re :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (spectralVonNeumannEntropy_le_diagonal (hPSD k).isHermitian (hPSD k) hUr hUl)
          (hWeight k)
    _ = ∑ i, ∑ k, p k * Real.negMulLog ((star U * ρ k * U) i i).re := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ i, Real.negMulLog (hMix.eigenvalues i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hEntry i]
        have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p)
          (p := fun k => ((star U * ρ k * U) i i).re) (fun k _ => hWeight k) hSum
          (fun k _ => Set.mem_Ici.mpr (hEntryNonneg k i))
        simpa only [smul_eq_mul] using h
    _ = spectralVonNeumannEntropy hMix := rfl

/-- A Hermitian idempotent (in particular a pure state) has zero entropy. -/
theorem spectralVonNeumannEntropy_eq_zero_of_idempotent {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hIdem : ρ * ρ = ρ) : spectralVonNeumannEntropy hρ = 0 := by
  unfold spectralVonNeumannEntropy
  refine Finset.sum_eq_zero fun i _ => ?_
  have hEig := hρ.mulVec_eigenvectorBasis i
  have hNe : (hρ.eigenvectorBasis i : Fin d → ℂ) ≠ 0 := by
    intro h
    exact hρ.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  have hSq : (hρ.eigenvalues i * hρ.eigenvalues i) • (hρ.eigenvectorBasis i : Fin d → ℂ) =
      hρ.eigenvalues i • (hρ.eigenvectorBasis i : Fin d → ℂ) := by
    rw [← hEig]
    conv_rhs => rw [← hIdem, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, hEig, smul_smul]
    rw [hEig, smul_smul]
  have hValue : hρ.eigenvalues i * hρ.eigenvalues i = hρ.eigenvalues i :=
    smul_left_injective ℝ hNe hSq
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hValue with h | h <;> simp [h]

/-- Positivity cannot be dropped: with `Real.negMulLog` extended to negative arguments, the
midpoint inequality between `-1` and `0` fails. -/
theorem negMulLog_not_concave_on_negatives :
    Real.negMulLog (2⁻¹ * (-1) + 2⁻¹ * 0) <
      2⁻¹ * Real.negMulLog (-1) + 2⁻¹ * Real.negMulLog 0 := by
  have hLog : Real.log (-(2⁻¹ : ℝ)) = -Real.log 2 := by rw [Real.log_neg_eq_log, Real.log_inv]
  have hPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hArg : (2⁻¹ * (-1) + 2⁻¹ * 0 : ℝ) = -(2⁻¹) := by ring
  rw [hArg]
  simp only [Real.negMulLog, hLog, Real.log_neg_eq_log, Real.log_one]
  linarith

end Coelestis.QuantumInformation
