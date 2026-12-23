import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Periodic derivatives

The derivative of a differentiable periodic real function has the same period.
-/

namespace CoelestisShared

theorem periodic_of_hasDerivAt {L : ℝ} {f f' : ℝ → ℝ}
    (hPer : ∀ x, f (x + L) = f x)
    (hD : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) : f' (x + L) = f' x := by
  have h1 : HasDerivAt (f ∘ fun y => y + L) (f' (x + L) * 1) x :=
    (hD (x + L)).comp x ((hasDerivAt_id' x).add_const L)
  rw [mul_one] at h1
  have h2 : (f ∘ fun y => y + L) = f := funext hPer
  rw [h2] at h1
  exact h1.unique (hD x)

end CoelestisShared
