import CoelestisStatements.GeneralRelativity.LovelockRestrictedAssembly
import Mathlib
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
theorem lovelock_parent_assembly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x) (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin 10 → Fin 4) → ℝ)
    (hRepeat : ∀ x a i j k, i ≠ j → i ≠ k → j ≠ k → a i = a j → a i = a k → C x a = 0)
    (hCoordinates : ∀ x u v, ∃ w, H x u v = ∑ a, w a * C x a) :
    (∀ x, f x = f 0 + D 0 x) ∧ (∀ x a, C x a = 0) :=
  lovelock_restricted_assembly f D H hD hH C hRepeat hCoordinates

end Coelestis.GeneralRelativity
