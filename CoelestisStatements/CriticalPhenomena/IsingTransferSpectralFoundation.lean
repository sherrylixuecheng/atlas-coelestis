import Mathlib.Analysis.Matrix.Spectrum

/-!
# CP-05 · Finite Hermitian transfer spectral interface

This foundation records the finite-dimensional spectral bookkeeping needed by a
transfer-matrix pressure argument. A real Hermitian matrix has an orthonormal
basis of eigenvectors and its trace is the sum of the corresponding real
 eigenvalues. It does not identify the Ising eigenvalues or their dispersion.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena

/-- A finite Hermitian transfer matrix admits an orthonormal eigenbasis and trace formula. -/
theorem ising_finite_spectral_foundation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (∃ e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
        ∀ j, A *ᵥ ⇑(e j) = hA.eigenvalues j • ⇑(e j)) ∧
      A.trace = ∑ j, (hA.eigenvalues j : ℝ) := by
  sorry

end Coelestis.CriticalPhenomena
