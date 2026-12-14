import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# RQ-08 · Two-particle no-pair projection in a finite basis

Choose an orthonormal eigenbasis of a one-particle reference Hamiltonian with real energies
`ε i`. The strictly positive spectral projector `P₊` has diagonal entries `1_{ε i > 0}`.
On the two-particle product basis the no-pair projector `Λ = P₊ ⊗ P₊` retains a configuration
exactly when both individual energies are positive, regardless of their sum.

For any two-particle Hermitian matrix `H` in that basis, including a Hamiltonian with
interactions, `Λ H Λ` is Hermitian, is supported on the retained sector and preserves the
matrix elements within it. The physical space of the compressed operator is the range of
`Λ`. The matrix on the full product basis represents its extension by zero.

The proof uses the Kronecker product of diagonal matrices, idempotence of the entries
`0` and `1`, and the formula for multiplication by a diagonal matrix. The basis and reference
energies are supplied. The fermionic antisymmetric restriction, continuum dissolution,
unbounded operators and the choice of a physical reference Hamiltonian are outside this
finite-dimensional result.
-/

namespace Coelestis.Relativistic

open Matrix
open scoped Kronecker

variable {ι : Type*} [DecidableEq ι]

/-- One-particle positive spectral projector in the chosen orthonormal eigenbasis. -/
noncomputable def positiveEnergyProjector (ε : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => if 0 < ε i then 1 else 0

/-- The no-pair projector requires positive energy for each of the two particles. -/
noncomputable def noPairProjector (ε : ι → ℝ) : Matrix (ι × ι) (ι × ι) ℂ :=
  positiveEnergyProjector ε ⊗ₖ positiveEnergyProjector ε

/-- **RQ-08.1.** The two-particle projector is diagonal and detects the positive-positive sector. -/
theorem noPairProjector_eq_diagonal (ε : ι → ℝ) :
    noPairProjector ε = diagonal (fun i : ι × ι => if 0 < ε i.1 ∧ 0 < ε i.2 then 1 else 0) := by
  rw [noPairProjector, positiveEnergyProjector, diagonal_kronecker_diagonal]
  congr 1
  ext i
  by_cases hFirst : 0 < ε i.1 <;> by_cases hSecond : 0 < ε i.2 <;> simp [hFirst, hSecond]

variable [Fintype ι]

/-- **RQ-08.2.** The two-particle no-pair projector is an orthogonal projection. -/
theorem noPairProjector_orthogonal (ε : ι → ℝ) :
    (noPairProjector ε).IsHermitian ∧
      noPairProjector ε * noPairProjector ε = noPairProjector ε := by
  rw [noPairProjector_eq_diagonal]
  constructor
  · rw [isHermitian_diagonal_iff]
    intro i
    split <;> simp [isSelfAdjoint_iff]
  · rw [diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp

/-- Compression of a two-particle Hamiltonian, extended by zero to the original basis. -/
noncomputable def noPairHamiltonian (ε : ι → ℝ) (H : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  noPairProjector ε * H * noPairProjector ε

/-- **RQ-08.3.** The compressed Hamiltonian is Hermitian and acts within the selected sector. -/
theorem noPairHamiltonian_supported (ε : ι → ℝ) (H : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : H.IsHermitian) :
    (noPairHamiltonian ε H).IsHermitian ∧
      noPairProjector ε * noPairHamiltonian ε H = noPairHamiltonian ε H ∧
      noPairHamiltonian ε H * noPairProjector ε = noPairHamiltonian ε H := by
  obtain ⟨hProjHerm, hProjIdem⟩ := noPairProjector_orthogonal ε
  unfold noPairHamiltonian
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hProjHerm.eq] using isHermitian_conjTranspose_mul_mul (noPairProjector ε) hHerm
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hProjIdem]
  · rw [Matrix.mul_assoc (_ * H), hProjIdem]

/-- **RQ-08.4.** Compression preserves matrix elements within the retained sector and sets
all entries with an excluded row or column to zero. This identity holds even before assuming
Hermiticity of the input matrix. -/
theorem noPairHamiltonian_apply (ε : ι → ℝ) (H : Matrix (ι × ι) (ι × ι) ℂ)
    (i j : ι × ι) :
    noPairHamiltonian ε H i j =
      if (0 < ε i.1 ∧ 0 < ε i.2) ∧ (0 < ε j.1 ∧ 0 < ε j.2) then H i j else 0 := by
  rw [noPairHamiltonian, noPairProjector_eq_diagonal, mul_diagonal, diagonal_mul]
  by_cases hRow : 0 < ε i.1 ∧ 0 < ε i.2 <;>
    by_cases hCol : 0 < ε j.1 ∧ 0 < ε j.2 <;> simp [hRow, hCol]

end Coelestis.Relativistic
