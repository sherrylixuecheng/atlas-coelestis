import Mathlib.Analysis.Matrix.Spectrum

/-!
# CP-05 · Finite Hermitian transfer spectral interface

A finite Hermitian transfer matrix has an eigenbasis and its trace is the sum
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
    (∃ e : ι → (ι → ℝ), ∀ j, A *ᵥ e j = hA.eigenvalues j • e j) ∧
      A.trace = ∑ j, (hA.eigenvalues j : ℝ) := by
  refine ⟨⟨fun j => hA.eigenvectorBasis j, fun j => hA.mulVec_eigenvectorBasis j⟩, ?_⟩
  exact hA.trace_eq_sum_eigenvalues

end Coelestis.CriticalPhenomena
