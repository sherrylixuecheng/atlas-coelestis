import Coelestis.GeneralRelativity.LovelockNormalFiberAffine

/-!
# GR-15 · Restricted Lovelock normal-fiber assembly

This combines the finite-dimensional normal-fiber cutoff with the affine jet
conclusion used in the local part of Lovelock's classification. The human
source is Lovelock, 1971, *The Einstein tensor and its generalizations*,
which derives the classification from naturality and divergence-free
conditions. Those geometric hypotheses are supplied explicitly here.
-/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

theorem lovelock_restricted_assembly {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin 10 → Fin 4) → ℝ)
    (hRepeat : ∀ x a i j k, i ≠ j → i ≠ k → j ≠ k →
      a i = a j → a i = a k → C x a = 0)
    (hCoordinates : ∀ x u v, ∃ w : (Fin 10 → Fin 4) → ℝ,
      H x u v = ∑ a, w a * C x a) :
    (∀ x, f x = f 0 + D 0 x) ∧
      (∀ x a, C x a = 0) := by
  have haff := lovelock_normal_fiber_affine f D H hD hH C hRepeat hCoordinates
  have hzero : ∀ x a, C x a = 0 := by
    intro x a
    exact lovelock_normal_coefficient_dimension_cutoff (k := 2) (by decide)
      (C x) (hRepeat x) a
  exact ⟨haff, hzero⟩

end Coelestis.GeneralRelativity
