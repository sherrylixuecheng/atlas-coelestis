import Coelestis.CriticalPhenomena.IsingTransferSpectralFoundation

/-! Tests for `IsingTransferSpectralFoundation` (CP-05).

Witness: the symmetric two-state transfer matrix `T = [[2, 1], [1, 2]]` (a zero-field Ising
transfer matrix up to scaling) is Hermitian, so the spectral interface applies to it.
Known answer: its trace is `4` (the eigenvalues are `1` and `3`), so the eigenvalues
returned by Mathlib's spectral theorem sum to `4`.
Non-degeneracy: the eigenbasis returned by the theorem is orthonormal, so each basis vector
has norm `1` and is nonzero (the zero family cannot serve as a witness). -/

set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

private def isingT : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma isingT_hermitian : isingT.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [isingT]

/-- Known answer: the trace of the transfer matrix is `4`. -/
private lemma isingT_trace : isingT.trace = 4 := by
  simp [isingT, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- Witness and known answer: the eigenvalue sum of the concrete matrix is `4`, and an
orthonormal eigenbasis exists. -/
example : ∑ j, isingT_hermitian.eigenvalues j = 4 ∧
    ∃ e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ j, isingT *ᵥ ⇑(e j) = isingT_hermitian.eigenvalues j • ⇑(e j) := by
  obtain ⟨hEig, hTrace⟩ := ising_finite_spectral_foundation isingT isingT_hermitian
  exact ⟨hTrace.symm.trans isingT_trace, hEig⟩

/-- Non-degeneracy: the eigenvectors supplied by the theorem are unit vectors, hence nonzero,
and each is a genuine eigenvector of the concrete transfer matrix. -/
example : ∃ e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
    ∀ j, ‖e j‖ = 1 ∧ e j ≠ 0 ∧
      isingT *ᵥ ⇑(e j) = isingT_hermitian.eigenvalues j • ⇑(e j) := by
  obtain ⟨⟨e, he⟩, -⟩ := ising_finite_spectral_foundation isingT isingT_hermitian
  refine ⟨e, fun j => ⟨e.orthonormal.1 j, ?_, he j⟩⟩
  intro h0
  have hNorm := e.orthonormal.1 j
  rw [h0, norm_zero] at hNorm
  exact zero_ne_one hNorm

end Coelestis.CriticalPhenomena
