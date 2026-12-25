import Mathlib.Analysis.Matrix.Spectrum

/-!
# CP-05 · Finite Hermitian transfer spectral interface

A finite Hermitian transfer matrix has an orthonormal eigenbasis and its trace is the sum
of its real eigenvalues. This is the finite spectral interface used before an
Ising-specific Kaufman dispersion formula. No dispersion or leading-eigenvalue
identification is asserted here.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena

theorem ising_finite_spectral_foundation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (∃ e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
        ∀ j, A *ᵥ ⇑(e j) = hA.eigenvalues j • ⇑(e j)) ∧
      A.trace = ∑ j, (hA.eigenvalues j : ℝ) := by
  exact ⟨⟨hA.eigenvectorBasis, hA.mulVec_eigenvectorBasis⟩, hA.trace_eq_sum_eigenvalues⟩

end Coelestis.CriticalPhenomena
