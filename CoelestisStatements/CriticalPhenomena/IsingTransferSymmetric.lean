import CoelestisStatements.CriticalPhenomena.IsingTorusTransfer
import Mathlib
import CoelestisStatements.CriticalPhenomena.IsingTransferSpectralFoundation

/-!
# CP-05 · Symmetric row transfer for the periodic Ising strip

Distribute the source-row interaction equally between the source and
target rows by a positive diagonal similarity. The resulting real matrix
is symmetric and entrywise strictly positive. Multiplying any of its
eigenvectors by the diagonal gauge transfers it back to the original
row convention, preserving positivity and eigenvalue. The spinor
diagonalization and the exact width dependence remain outside this step.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)
open scoped Matrix

def isingSymmetricNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  Fin.lastCases 0 Fin.succ i

/-- The intrarow half weight for the periodic row. -/
noncomputable def isingTransferDiagonal (w : ℕ) (K : ℝ) (a : Fin (w + 1) → Bool) : ℝ :=
  Real.exp ((K / 2) * ∑ x, IsingModel.spin (a x) * IsingModel.spin (a (isingSymmetricNext x)))

/-- The transfer matrix with half of each row's intrarow energy assigned to a link. -/
noncomputable def isingTransferSymmetric (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b => isingTransferDiagonal w K a * isingTransferDiagonal w K b *
    Real.exp (K * ∑ x, IsingModel.spin (a x) * IsingModel.spin (b x))

/-- The symmetric form is positive and satisfies the diagonal similarity
in the original row convention. -/
theorem ising_transfer_symmetric_gauge (w : ℕ) (K : ℝ)
    (a b : Fin (w + 1) → Bool) :
    0 < isingTransferSymmetric w K a b ∧
      isingTransferSymmetric w K a b = isingTransferSymmetric w K b a ∧
      isingTorusTransfer w K a b * isingTransferDiagonal w K b =
        isingTransferDiagonal w K a * isingTransferSymmetric w K a b := by
  sorry

/-- The symmetrized finite-width transfer matrix is Hermitian. -/
theorem ising_transfer_symmetric_isHermitian (w : ℕ) (K : ℝ) :
    (isingTransferSymmetric w K).IsHermitian := by
  sorry

/-- The finite-width symmetric transfer trace is the sum of its real spectral
eigenvalues.  This is the concrete trace interface used before inserting an
Ising-specific dispersion relation. -/
theorem ising_transfer_symmetric_trace_eq_sum_eigenvalues (w : ℕ) (K : ℝ) :
    Matrix.trace (isingTransferSymmetric w K) =
      ∑ j, ((ising_transfer_symmetric_isHermitian w K).eigenvalues j : ℝ) := by
  sorry

/-- The diagonal gauge carries a positive symmetric eigenvector to a
positive eigenvector for the original periodic row transfer. -/
theorem ising_transfer_eigenvector_from_symmetric (w : ℕ) (K r : ℝ)
    (v : (Fin (w + 1) → Bool) → ℝ) (hv : ∀ i, 0 < v i)
    (he : isingTransferSymmetric w K *ᵥ v = r • v) :
    (∀ i, 0 < isingTransferDiagonal w K i * v i) ∧
      isingTorusTransfer w K *ᵥ (fun i => isingTransferDiagonal w K i * v i) =
        r • (fun i => isingTransferDiagonal w K i * v i) := by
  sorry

end Coelestis.CriticalPhenomena
