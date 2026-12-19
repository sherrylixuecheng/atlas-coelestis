import Mathlib

/-!
# MK-22 · Schwartz multiplier of the one-dimensional biharmonic heat kernel

In the 2π Fourier convention the multiplier at unit time is
exp(-(2π)^4 ξ^4). Its derivatives are polynomial multiples of the same
function. The exponential series bounds every weighted monomial.
-/

set_option autoImplicit false
open Polynomial Real
open scoped SchwartzMap ContDiff
namespace Coelestis.Microstructure

noncomputable def grooveWeight (a x : ℝ) : ℝ := Real.exp (-(a * x ^ 4))

theorem groove_weight_deriv (a x : ℝ) :
    HasDerivAt (grooveWeight a) (-4 * a * x ^ 3 * grooveWeight a x) x := by
  sorry

theorem groove_weight_polynomial (a : ℝ) (n : ℕ) :
    ∃ p : ℝ[X], ∀ x, iteratedDeriv n (grooveWeight a) x = p.eval x * grooveWeight a x := by
  sorry

theorem groove_weight_bound {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (x : ℝ) :
    |x| ^ n * grooveWeight a x ≤ (n.factorial : ℝ) := by
  sorry

theorem groove_weight_decay {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (p : ℝ[X]) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖p.eval x * grooveWeight a x‖ ≤ C := by
  sorry

noncomputable def grooveMultiplier (a : ℝ) (ha : 1 ≤ a) : 𝓢(ℝ, ℝ) where
  toFun := grooveWeight a
  smooth' := by unfold grooveWeight; fun_prop
  decay' := by
    intro k n
    obtain ⟨p,hp⟩ := groove_weight_polynomial a n
    obtain ⟨C,hC⟩ := groove_weight_decay ha k p
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
    exact hC x

end Coelestis.Microstructure
