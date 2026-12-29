import Coelestis.QuantumInformation.SpectralVonNeumannEntropy

/-!
# Tests for the spectral von Neumann entropy (QI-01)

Known answer: the zero matrix has all eigenvalues zero, so its entropy is `0`.
Witness: the `1 × 1` identity is a density matrix, the identity is unitary, and the
two bounds pin its entropy to `log 1 = 0`; unitary invariance applies to it.
-/

namespace Coelestis.QuantumInformation.Test

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

/-- Known answer: the entropy of the zero matrix is `0`. -/
example (d : ℕ) (hZ : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian) :
    spectralVonNeumannEntropy hZ = 0 := by
  have hZero : hZ.eigenvalues = 0 := hZ.eigenvalues_eq_zero_iff.mpr rfl
  have hEach : ∀ i, hZ.eigenvalues i = 0 := fun i => congrFun hZero i
  simp only [spectralVonNeumannEntropy, hEach, Real.negMulLog_zero, Finset.sum_const_zero]

/-- The one-dimensional state has zero entropy, by the two bounds. -/
example : spectralVonNeumannEntropy
    (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian) = 0 := by
  have hTrace : (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1 := by simp [Matrix.trace_one]
  have hLower := spectralVonNeumannEntropy_nonneg Matrix.isHermitian_one
    Matrix.PosSemidef.one hTrace
  have hUpper := spectralVonNeumannEntropy_le_log_dim Matrix.isHermitian_one
    Matrix.PosSemidef.one hTrace
  simp only [Nat.cast_one, Real.log_one] at hUpper
  exact le_antisymm hUpper hLower

/-- Unitary invariance applied with the identity unitary. -/
example (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    (hConj : ((1 : Matrix (Fin d) (Fin d) ℂ) * ρ * star 1).IsHermitian) :
    spectralVonNeumannEntropy hConj = spectralVonNeumannEntropy hρ :=
  spectralVonNeumannEntropy_unitary_conj hρ (Submonoid.one_mem _) hConj

/-- The qubit state `diag(1/3, 2/3)` is a density matrix. -/
private theorem diag_psd : (Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp [Complex.le_def] <;> norm_num)

private theorem diag_trace : (Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]).trace = 1 := by
  simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

/-- A mixed qubit state: both bounds apply, `0 ≤ S ≤ log 2`. -/
example : 0 ≤ spectralVonNeumannEntropy diag_psd.isHermitian ∧
    spectralVonNeumannEntropy diag_psd.isHermitian ≤ Real.log 2 := by
  refine ⟨spectralVonNeumannEntropy_nonneg _ diag_psd diag_trace, ?_⟩
  simpa using spectralVonNeumannEntropy_le_log_dim diag_psd.isHermitian diag_psd diag_trace

/-- Unitary invariance with the non-identity Pauli `X`, which swaps the two populations. -/
example (hConj : (!![0, 1; 1, 0] * Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3] *
      star !![(0 : ℂ), 1; 1, 0]).IsHermitian) :
    spectralVonNeumannEntropy hConj = spectralVonNeumannEntropy diag_psd.isHermitian := by
  apply spectralVonNeumannEntropy_unitary_conj
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- The rank-deficient qubit states `diag(1, 0)` and `diag(0, 1)`. -/
private def qubitBasisStates : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.diagonal ![(1 : ℂ), 0], Matrix.diagonal ![(0 : ℂ), 1]]

private theorem qubitBasisStates_psd : ∀ i, (qubitBasisStates i).PosSemidef := by
  intro i
  fin_cases i <;>
    exact Matrix.PosSemidef.diagonal (fun j => by fin_cases j <;> simp)

private theorem qubitBasisStates_mix_hermitian :
    (∑ i, (fun _ : Fin 2 => (1 / 2 : ℝ)) i • qubitBasisStates i).IsHermitian :=
  (Matrix.posSemidef_sum _ (fun i _ => (qubitBasisStates_psd i).smul (by norm_num))).isHermitian

/-- Witness for the restored concavity: the equal mixture of two rank-one (hence
rank-deficient) qubit states; every hypothesis is discharged. -/
example : ∑ i, (fun _ : Fin 2 => (1 / 2 : ℝ)) i *
        spectralVonNeumannEntropy (qubitBasisStates_psd i).isHermitian ≤
      spectralVonNeumannEntropy qubitBasisStates_mix_hermitian :=
  spectralVonNeumannEntropy_concave qubitBasisStates _ qubitBasisStates_psd
    (fun i => by fin_cases i <;> simp [qubitBasisStates, Matrix.trace_diagonal, Fin.sum_univ_two])
    _ (fun _ => by norm_num) (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num)
    qubitBasisStates_mix_hermitian

/-- Known answer: a computational-basis pure state has zero entropy, in all three definitions. -/
example : spectralVonNeumannEntropy (MState.pure (Ket.basis (0 : Fin 2))).M.H = 0 :=
  spectralVonNeumannEntropy_pure _

example : Sᵥₙ (MState.pure (Ket.basis (0 : Fin 2))) = 0 := by
  rw [← spectralVonNeumannEntropy_eq_Sᵥₙ, spectralVonNeumannEntropy_pure]

example : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (MState.pure (Ket.basis (0 : Fin 2))).M.mat).vonNeumannEntropy = 0 := by
  rw [vonNeumannEntropy_toEuclideanCLM_eq_spectral (MState.pure (Ket.basis (0 : Fin 2))).M.H,
    spectralVonNeumannEntropy_pure]

/-- Unitary invariance of `Sᵥₙ` with the Pauli `X`, mapping `|0⟩⟨0|` to `|1⟩⟨1|`. -/
example (ρ σ : MState (Fin 2))
    (hConj : σ.M.mat = !![0, 1; 1, 0] * ρ.M.mat * star !![(0 : ℂ), 1; 1, 0]) :
    Sᵥₙ σ = Sᵥₙ ρ := by
  refine Sᵥₙ_unitary_conj ρ σ ?_ hConj
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

end Coelestis.QuantumInformation.Test
