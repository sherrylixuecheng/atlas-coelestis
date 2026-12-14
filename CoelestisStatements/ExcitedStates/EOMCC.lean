import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# ES-02 · EOM-CC as an eigenproblem of the similarity-transformed Hamiltonian (statement)

**Theory.** Equation-of-motion coupled cluster (Stanton and Bartlett 1993): after a
coupled-cluster calculation with cluster operator `T`, excitation energies are differences
between eigenvalues of the similarity-transformed Hamiltonian `H̄ = e^{−T} H e^{T}` and the
ground-state energy. Because `H̄` is similar to `H`,
in the full (untruncated) space it has exactly the eigenvalues of `H`; its right eigenvectors
`R` give eigenvectors `e^{T} R` of `H`, its left eigenvectors `L` give left eigenvectors
`L e^{−T}` of `H`, and left and right eigenvectors of distinct eigenvalues are biorthogonal.
`H̄` is in general not Hermitian, which is why EOM-CC has distinct left and right eigenvectors.

**Setting.** Finite square complex matrices on an arbitrary finite index type `ι` (the
configuration basis): `H` is any matrix (Hermiticity is not needed except in the
counterexample), `T` is any matrix (not necessarily an excitation operator or nilpotent).
`H̄` is fqchem's `FQChem.VariationalMethods.transformed H T = exp (−T) * H * exp T` (CR-08),
with Mathlib's matrix exponential `NormedSpace.exp` and `Matrix.exp_neg`
(`exp (−T) = (exp T)⁻¹`). Eigenvalues are the Mathlib `spectrum ℂ`; right eigenvectors are
`H̄ *ᵥ R = E • R`, left eigenvectors `L ᵥ* H̄ = E • L`; the biorthogonality pairing is the bilinear
`L ⬝ᵥ R` (no complex conjugation). The non-Hermiticity example is `H = σ_z = [[1, 0], [0, −1]]`,
`T = [[0, 1], [0, 0]]` (`T² = 0`), giving `H̄ = [[1, 2], [0, −1]]`.

**Not covered.** Truncated excitation spaces (EOM-CCSD, EOM-CCSDT, …), where `T` and the
excitation operators `R` are restricted to low excitation ranks and `H̄` is diagonalized only in
a projected subspace: its eigenvalues are then approximations, not exact eigenvalues of `H`.
Also not covered: the second-quantized form of `T` and `R` as excitation operators, the
ground-state CC amplitude equations (`H̄` has the reference as right eigenvector) and the
resulting block structure of `H̄`, the EOM-CC Λ equations, ionization/attachment (IP/EA)
variants, completeness of the biorthogonal eigenbasis (diagonalizability of `H̄`), and
defective (non-diagonalizable) cases.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ExcitedStates/EOMCC.lean` under the same names.
-/

namespace Coelestis.ExcitedStates

open Matrix NormedSpace FQChem.VariationalMethods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e^{−T}` is the matrix inverse of `e^{T}` (Mathlib `Matrix.exp_neg`), and `e^{T}` is
invertible (`Matrix.isUnit_exp`). -/
theorem eomcc_exp_neg (T : Matrix ι ι ℂ) : exp (-T) = (exp T)⁻¹ ∧ IsUnit (exp T) := by
  sorry

/-- `H̄ = e^{−T} H e^{T}` and `H` have the same characteristic polynomial. -/
theorem eomcc_charpoly (H T : Matrix ι ι ℂ) : (transformed H T).charpoly = H.charpoly := by
  sorry

/-- `H̄ = e^{−T} H e^{T}` and `H` have the same spectrum (set of eigenvalues). -/
theorem eomcc_spectrum (H T : Matrix ι ι ℂ) : spectrum ℂ (transformed H T) = spectrum ℂ H := by
  sorry

/-- Right eigenvectors: `R ↦ e^{T} R` carries the nonzero right eigenvectors of `H̄` with
eigenvalue `E` exactly onto nonzero right eigenvectors of `H` with eigenvalue `E`. -/
theorem eomcc_right_eigenvector (H T : Matrix ι ι ℂ) (R : ι → ℂ) (E : ℂ) :
    (R ≠ 0 ∧ transformed H T *ᵥ R = E • R) ↔
      (exp T *ᵥ R ≠ 0 ∧ H *ᵥ (exp T *ᵥ R) = E • (exp T *ᵥ R)) := by
  sorry

/-- Left eigenvectors: `L ↦ L e^{−T}` carries the nonzero left eigenvectors of `H̄` with
eigenvalue `E` exactly onto nonzero left eigenvectors of `H` with eigenvalue `E`. -/
theorem eomcc_left_eigenvector (H T : Matrix ι ι ℂ) (L : ι → ℂ) (E : ℂ) :
    (L ≠ 0 ∧ L ᵥ* transformed H T = E • L) ↔
      (L ᵥ* exp (-T) ≠ 0 ∧ (L ᵥ* exp (-T)) ᵥ* H = E • (L ᵥ* exp (-T))) := by
  sorry

/-- The left–right pairing is preserved by the maps: `(L e^{−T}) · (e^{T} R) = L · R`. -/
theorem eomcc_pairing (T : Matrix ι ι ℂ) (L R : ι → ℂ) :
    (L ᵥ* exp (-T)) ⬝ᵥ (exp T *ᵥ R) = L ⬝ᵥ R := by
  sorry

/-- Biorthogonality: a left eigenvector and a right eigenvector of `H̄` belonging to distinct
eigenvalues have zero pairing `L · R = 0` (no complex conjugation). -/
theorem eomcc_biorthogonal (H T : Matrix ι ι ℂ) (L R : ι → ℂ) (E₁ E₂ : ℂ)
    (hLeft : L ᵥ* transformed H T = E₁ • L) (hRight : transformed H T *ᵥ R = E₂ • R)
    (hNe : E₁ ≠ E₂) : L ⬝ᵥ R = 0 := by
  sorry

/-- The Hermitian Hamiltonian `σ_z = [[1, 0], [0, −1]]` of the counterexample. -/
def eomccExampleH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The nilpotent cluster operator `T = [[0, 1], [0, 0]]` of the counterexample. -/
def eomccExampleT : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `eomccExampleH` is Hermitian and `eomccExampleT` is nilpotent (`T² = 0`). -/
theorem eomccExample_hermitian_nilpotent :
    eomccExampleH.IsHermitian ∧ IsNilpotent eomccExampleT := by
  sorry

/-- For the example, `H̄ = e^{−T} H e^{T} = [[1, 2], [0, −1]]`. -/
theorem eomccExample_transformed :
    transformed eomccExampleH eomccExampleT = !![1, 2; 0, -1] := by
  sorry

/-- `H̄` need not be Hermitian: for the Hermitian `H = σ_z` and the nilpotent
`T = [[0, 1], [0, 0]]`, `e^{−T} H e^{T}` is not Hermitian. -/
theorem eomcc_not_hermitian :
    ∃ H T : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧ IsNilpotent T ∧ ¬ (transformed H T).IsHermitian := by
  sorry

end Coelestis.ExcitedStates
