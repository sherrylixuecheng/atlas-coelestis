import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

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

Not covered: concavity, vanishing on pure states, and any bridge to the Physlib (`Sᵥₙ`) or
AxQMLib entropy definitions; infinite-dimensional states.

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

end Coelestis.QuantumInformation
