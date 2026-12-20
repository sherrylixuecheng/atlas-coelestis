import Coelestis.GeneralRelativity.LovelockRestrictedAssembly

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x) (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin 10 → Fin 4) → ℝ)
    (hRepeat : ∀ x a i j k, i ≠ j → i ≠ k → j ≠ k → a i = a j → a i = a k → C x a = 0)
    (hCoordinates : ∀ x u v, ∃ w : (Fin 10 → Fin 4) → ℝ, H x u v = ∑ a, w a * C x a) :
    ∀ x, f x = f 0 + D 0 x :=
  (lovelock_restricted_assembly f D H hD hH C hRepeat hCoordinates).1

end Coelestis.GeneralRelativity
