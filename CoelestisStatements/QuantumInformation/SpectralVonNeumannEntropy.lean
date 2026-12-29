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

/-- The von Neumann entropy of a density matrix is nonnegative. -/
theorem spectralVonNeumannEntropy_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hPSD : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    0 ≤ spectralVonNeumannEntropy hρ := by
  sorry

/-- The von Neumann entropy of a `d`-dimensional density matrix is at most `log d`. -/
theorem spectralVonNeumannEntropy_le_log_dim {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hPSD : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    spectralVonNeumannEntropy hρ ≤ Real.log d := by
  sorry

/-- Unitary invariance: conjugating by a unitary leaves the von Neumann entropy unchanged.
The eigenvalue functions of `ρ` and `U ρ U*` are in fact equal. -/
theorem spectralVonNeumannEntropy_unitary_conj {d : ℕ} {ρ U : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hUnitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hConj : (U * ρ * star U).IsHermitian) :
    spectralVonNeumannEntropy hConj = spectralVonNeumannEntropy hρ := by
  sorry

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
  sorry

/-- Bridge to AxQMLib: the operator entropy of `toEuclideanCLM ρ` is the spectral entropy. -/
theorem vonNeumannEntropy_toEuclideanCLM_eq_spectral {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ρ).vonNeumannEntropy =
      spectralVonNeumannEntropy hρ := by
  sorry

/-- Concavity of the von Neumann entropy for every finite mixture of density matrices. -/
theorem Sᵥₙ_mixture_concave {d : Type*} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (ρ : ι → MState d) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (σ : MState d)
    (hMix : σ.M = ∑ i, p i • (ρ i).M) :
    ∑ i, p i * Sᵥₙ (ρ i) ≤ Sᵥₙ σ := by
  sorry

/-- Unitary invariance of Physlib's `Sᵥₙ`: if `σ = U ρ U*` with `U` unitary then
`Sᵥₙ σ = Sᵥₙ ρ`. -/
theorem Sᵥₙ_unitary_conj {d : ℕ} (ρ σ : MState (Fin d)) {U : Matrix (Fin d) (Fin d) ℂ}
    (hUnitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hConj : σ.M.mat = U * ρ.M.mat * star U) : Sᵥₙ σ = Sᵥₙ ρ := by
  sorry

/-- A pure state has zero spectral entropy. -/
theorem spectralVonNeumannEntropy_pure {d : ℕ} (ψ : Ket (Fin d)) :
    spectralVonNeumannEntropy (MState.pure ψ).M.H = 0 := by
  sorry

/-- Concavity of the spectral entropy for every finite mixture of density matrices,
including rank-deficient ones. -/
theorem spectralVonNeumannEntropy_concave {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ) (hHerm : ∀ i, (ρ i).IsHermitian)
    (hPSD : ∀ i, (ρ i).PosSemidef) (hTrace : ∀ i, (ρ i).trace = 1)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1)
    (hMix : (∑ i, p i • ρ i).IsHermitian) :
    ∑ i, p i * spectralVonNeumannEntropy (hHerm i) ≤ spectralVonNeumannEntropy hMix := by
  sorry

/-- Concavity of AxQMLib's operator entropy on matrix density operators, without the
positive-eigenvalue hypothesis of `vonNeumannEntropy_convex_combination_le`. -/
theorem vonNeumannEntropy_toEuclideanCLM_concave {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ)
    (hPSD : ∀ i, (ρ i).PosSemidef) (hTrace : ∀ i, (ρ i).trace = 1)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1) :
    ∑ i, p i * (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ i)).vonNeumannEntropy ≤
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (∑ i, p i • ρ i)).vonNeumannEntropy := by
  sorry

end Coelestis.QuantumInformation
