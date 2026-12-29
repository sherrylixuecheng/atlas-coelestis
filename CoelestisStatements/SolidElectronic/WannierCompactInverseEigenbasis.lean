import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# BS-15 · Complete eigenbasis for a compact injective inverse

The compact self-adjoint spectral theorem in Mathlib gives a trivial
orthogonal complement for the sum of the eigenspaces. Finite-dimensional
orthonormal bases on the eigenspaces are assembled into a Hilbert basis
indexed by their dependent sum. Injectivity excludes zero as an eigenvalue.
This is the spectral step for obtaining a complete eigenbasis from a compact
symmetric resolvent in the periodic Bloch fiber.

Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Module Module.End
open scoped InnerProduct

/-- An injective compact symmetric operator on a complex Hilbert space
has a complete orthonormal eigenbasis with real nonzero eigenvalues. -/
theorem wannier_compact_injective_symmetric_eigenbasis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hCompact : IsCompactOperator T) (hSym : T.IsSymmetric)
    (hInjective : Function.Injective T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (eig : ι → ℝ),
      (∀ i, eig i ≠ 0) ∧ ∀ i, T (b i) = (eig i : ℂ) • b i := by
  sorry

end Coelestis.SolidElectronic
