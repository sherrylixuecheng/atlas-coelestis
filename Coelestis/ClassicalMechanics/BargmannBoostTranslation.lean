import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bargmann mass extension for boosts and translations (CM-45)

Restrict to collinear boosts and spatial translations at fixed time.
The bilinear mass cocycle yields a central extension of this abelian
subgroup. The group laws and the central commutator are explicit.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The one-dimensional Bargmann boost-translation law, with central coefficient m. -/
def bargmannBoostTranslation (m : ℝ) (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + m * p.1 * q.2.1)

/-- The inverse in the centrally extended boost-translation subgroup. -/
def bargmannBoostTranslationInv (m : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.1, -p.2.1, -p.2.2 + m * p.1 * p.2.1)

/-- The mass-twisted boost-translation composition satisfies the group laws. -/
theorem bargmann_boost_translation_laws (m : ℝ) (p q r : ℝ × ℝ × ℝ) :
    let mul := bargmannBoostTranslation m
    let inv := bargmannBoostTranslationInv m
    mul (mul p q) r = mul p (mul q r) ∧
      mul p (0, 0, 0) = p ∧ mul (0, 0, 0) p = p ∧
      mul p (inv p) = (0, 0, 0) ∧ mul (inv p) p = (0, 0, 0) := by
  rcases p with ⟨v, x, z⟩
  rcases q with ⟨v', x', z'⟩
  rcases r with ⟨v'', x'', z''⟩
  simp [bargmannBoostTranslation, bargmannBoostTranslationInv, Prod.mk.injEq]
  <;> and_intros <;> first | trivial | ring

/-- The commutator lies in the center and measures the mass times the boost-translation pairing. -/
theorem bargmann_boost_translation_commutator (m : ℝ) (p q : ℝ × ℝ × ℝ) :
    let mul := bargmannBoostTranslation m
    let inv := bargmannBoostTranslationInv m
    mul (mul (mul p q) (inv p)) (inv q) =
      (0, 0, m * (p.1 * q.2.1 - q.1 * p.2.1)) := by
  simp [bargmannBoostTranslation, bargmannBoostTranslationInv, Prod.mk.injEq]
  ring

end Coelestis.ClassicalMechanics
