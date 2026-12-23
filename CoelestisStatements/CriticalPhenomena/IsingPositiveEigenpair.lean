import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian

/-!
# CP-05 · Positive leading eigenpair of the row transfer matrix

A symmetric strictly positive matrix maximizes its quadratic form on
the Euclidean unit sphere. Componentwise absolute values leave the
constraint unchanged and cannot decrease the quadratic form. The
maximizer is an eigenvector, and the strictly positive entries of the
matrix make every component of its image strictly positive. The
positive diagonal similarity carries this eigenpair to the row transfer.
-/

set_option autoImplicit false
open Matrix WithLp Set Metric
open scoped Matrix BigOperators

namespace Coelestis.CriticalPhenomena

theorem positive_symmetric_matrix_eigenpair {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hp : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  sorry

theorem ising_transfer_positive_eigenpair (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v := by
  sorry

theorem ising_transfer_positive_eigenvector_nezero (w : ℕ) (K : ℝ)
    (r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hv : ∀ i, 0 < v i) :
    v ≠ 0 := by
  sorry

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

theorem ising_transfer_positive_eigenpair_exists (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v := by
  sorry

end Coelestis.CriticalPhenomena
