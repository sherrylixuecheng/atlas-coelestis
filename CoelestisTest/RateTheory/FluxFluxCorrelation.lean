import Coelestis.RateTheory.FluxFluxCorrelation
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # RT-17 · Flux–flux correlation checks

A two-level system with Hamiltonian `σx` and dividing-surface projector `|0⟩⟨0|`.
The flux operator is `σy`, the hypotheses of `fluxOp_isHermitian` hold together with the
projector property, and at `β = 0` the zero-time flux–flux value is `tr(σy²) = 2`. -/

namespace CoelestisTest.RateTheory.FluxFluxCorrelation

open Coelestis.RateTheory

/-- Two-level Hamiltonian `σx`. -/
private def hamX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Dividing-surface projector onto the first level. -/
private def projL : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private theorem hamX_isHermitian : hamX.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hamX]

private theorem projL_isHermitian : projL.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [projL]

private theorem projL_idem : projL * projL = projL := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projL, Matrix.mul_apply, Fin.sum_univ_two]

/-- Known answer: `i[σx, |0⟩⟨0|] = σy`. -/
private theorem fluxOp_hamX_projL : fluxOp hamX projL = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fluxOp, hamX, projL, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-vacuity: Hermitian Hamiltonian and Hermitian idempotent side operator together,
with the resulting Hermitian flux operator. -/
example : hamX.IsHermitian ∧ projL.IsHermitian ∧ projL * projL = projL ∧
    (fluxOp hamX projL).IsHermitian :=
  ⟨hamX_isHermitian, projL_isHermitian, projL_idem,
    fluxOp_isHermitian hamX_isHermitian projL_isHermitian⟩

/-- The flux operator `σy` is not zero, so the example is not degenerate. -/
example : fluxOp hamX projL ≠ 0 := by
  rw [fluxOp_hamX_projL]
  intro hZero
  have h01 := congrFun (congrFun hZero 0) 1
  simp at h01

/-- Independent check of zero flux average at infinite temperature: `tr σy = 0`. -/
example : (fluxOp hamX projL).trace = 0 := by
  rw [fluxOp_hamX_projL, Matrix.trace_fin_two]
  simp

/-- Known answer at `β = 0`: `C_ff(0) = tr(σy σy) = 2`. -/
example : fluxFluxCorr 0 hamX projL 0 = 2 := by
  have hB : boltzmannOp (0 : ℝ) hamX = 1 := by
    simp [boltzmannOp, NormedSpace.exp_zero]
  rw [fluxFluxCorr_zero, hB, one_mul, fluxOp_hamX_projL, Matrix.mul_fin_two,
    Matrix.trace_fin_two]
  norm_num

/-- The Heisenberg operator at time zero is the flux operator itself. -/
example : heisenbergOp hamX (fluxOp hamX projL) 0 = !![0, -Complex.I; Complex.I, 0] := by
  rw [heisenbergOp_zero, fluxOp_hamX_projL]

/-- The derivative identity on the concrete two-level system. -/
example (β t : ℝ) :
    HasDerivAt (fluxSideCorr β hamX projL) (fluxFluxCorr β hamX projL t) t :=
  fluxSideCorr_hasDerivAt β hamX projL t

end CoelestisTest.RateTheory.FluxFluxCorrelation
