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

private def isingSymmetricNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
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
  refine ⟨by unfold isingTransferSymmetric isingTransferDiagonal; positivity, ?_, ?_⟩
  · unfold isingTransferSymmetric
    rw [mul_comm (isingTransferDiagonal w K a), show
      (∑ x, IsingModel.spin (a x) * IsingModel.spin (b x)) =
      ∑ x, IsingModel.spin (b x) * IsingModel.spin (a x) from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  · unfold isingTransferSymmetric isingTransferDiagonal isingTorusTransfer
    simp only [← Real.exp_add, Finset.sum_add_distrib]
    congr 1
    change K * ((∑ x, IsingModel.spin (a x) * IsingModel.spin (a (isingSymmetricNext x))) +
      ∑ x, IsingModel.spin (a x) * IsingModel.spin (b x)) +
      K / 2 * (∑ x, IsingModel.spin (b x) * IsingModel.spin (b (isingSymmetricNext x))) =
      _
    ring

/-- The symmetrized finite-width transfer matrix is Hermitian. -/
theorem ising_transfer_symmetric_isHermitian (w : ℕ) (K : ℝ) :
    (isingTransferSymmetric w K).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simpa [ising_transfer_symmetric_gauge w K a b |>.2.1]

/-- The finite-width symmetric transfer trace is the sum of its real spectral
eigenvalues.  This is the concrete trace interface used before inserting an
Ising-specific dispersion relation. -/
theorem ising_transfer_symmetric_trace_eq_sum_eigenvalues (w : ℕ) (K : ℝ) :
    Matrix.trace (isingTransferSymmetric w K) =
      ∑ j, ((ising_transfer_symmetric_isHermitian w K).eigenvalues j : ℝ) := by
  exact (ising_transfer_symmetric_isHermitian w K).trace_eq_sum_eigenvalues

/-- The diagonal gauge carries a positive symmetric eigenvector to a
positive eigenvector for the original periodic row transfer. -/
theorem ising_transfer_eigenvector_from_symmetric (w : ℕ) (K r : ℝ)
    (v : (Fin (w + 1) → Bool) → ℝ) (hv : ∀ i, 0 < v i)
    (he : isingTransferSymmetric w K *ᵥ v = r • v) :
    (∀ i, 0 < isingTransferDiagonal w K i * v i) ∧
      isingTorusTransfer w K *ᵥ (fun i => isingTransferDiagonal w K i * v i) =
        r • (fun i => isingTransferDiagonal w K i * v i) := by
  refine ⟨fun i => mul_pos (Real.exp_pos _) (hv i), ?_⟩
  funext i
  calc
    _ = isingTransferDiagonal w K i * ((isingTransferSymmetric w K) *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, (ising_transfer_symmetric_gauge w K i j).2.2, mul_assoc]
    _ = _ := by
      rw [he]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

end CoelestisStatements.CriticalPhenomena
