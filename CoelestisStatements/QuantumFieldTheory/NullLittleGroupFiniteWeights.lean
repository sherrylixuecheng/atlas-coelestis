import Mathlib

/-!
# QF-02 · Finite translation weights of the null little group

In a supplied finite simultaneous weight basis for the commuting translation
subgroup, rotation covariance sends each translation character into the same
finite set of weights. Continuity in the rotation angle makes each such
value constant. The half-turn reverses the translations, and divisibility of
the additive translation plane forces every character to be trivial.
This covers the translation obstruction in a finite weight basis. It does
not construct that basis from a unitary representation, induce the helicity
representation, or classify continuous-spin representations.
-/

set_option autoImplicit false

open Set

namespace Coelestis.QuantumFieldTheory

/-- A rotation of the complex translation coordinate. The spin cover can
parameterize this same action by twice the spin angle. -/
noncomputable def nullLittleTranslationRotate (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * z

/-- Finite joint weights and rotation covariance force the null translations to act trivially. -/
theorem nullLittleGroup_finiteWeights_trivial {n : ℕ}
    (χ : Fin n → AddChar ℂ ℂ) (hχ : ∀ j, Continuous (χ j))
    (R : ℝ → (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hCov : ∀ (θ : ℝ) (z : ℂ) (v : Fin n → ℂ) (j : Fin n),
      χ j (nullLittleTranslationRotate θ z) * R θ v j =
        R θ (fun k => χ k z * v k) j) :
    ∀ (i : Fin n) (z : ℂ), χ i z = 1 := by
  sorry

end Coelestis.QuantumFieldTheory
