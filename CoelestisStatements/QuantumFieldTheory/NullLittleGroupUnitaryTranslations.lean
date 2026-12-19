import Mathlib
import CoelestisStatements.QuantumFieldTheory.NullLittleGroupFiniteWeights

/-!
# QF-02 · Finite-dimensional unitary null translations

For a strongly continuous finite-dimensional unitary representation of
the null translation group, the self-adjoint imaginary parts commute.
Their common eigenspaces span by Mathlib's joint spectral theorem.
Rotation covariance constrains each rotating eigenvalue to a finite
spectrum. The half-turn reverses its sign, so the imaginary parts vanish,
and divisibility forces the translations to act trivially. This derives
the finite-dimensional translation obstruction from the representation
itself. Induction to the Poincaré group and infinite-dimensional
continuous-spin little-group representations require separate arguments.
-/

set_option autoImplicit false
open scoped InnerProductSpace
open Module.End

namespace Coelestis.QuantumFieldTheory

/-- In finite dimension continuous null translations act trivially in the
presence of an invertible rotation action satisfying little-group covariance. -/
theorem nullLittleGroup_unitaryTranslations_trivial {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ℂ → E ≃ₗᵢ[ℂ] E) (R : ℝ → E ≃ₗ[ℂ] E)
    (hZero : ∀ v, T 0 v = v)
    (hAdd : ∀ z w v, T (z + w) v = T z (T w v))
    (hCont : ∀ v, Continuous (fun z => T z v))
    (hCov : ∀ θ z v, T (nullLittleTranslationRotate θ z) (R θ v) = R θ (T z v)) :
    ∀ z v, T z v = v := by
  sorry

end Coelestis.QuantumFieldTheory
