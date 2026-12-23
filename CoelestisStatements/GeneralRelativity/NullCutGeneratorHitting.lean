import Mathlib

/-!
# GR-27 · Later cuts of complete generators under a uniform time slope

A time function along an affinely parametrized complete generator with
time derivative bounded below by a strictly positive constant hits
every later cut once. Applying this generator by generator gives an
injective transport to the later level when distinct generators are
disjoint. This covers a smooth family with the stated global slope and
disjointness assumptions. General event-horizon regularity, completeness
and the area Jacobian are additional geometric inputs.
-/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

/-- The positive slope gives a quantitative upper bound on the hitting parameter. -/
theorem null_cut_later_hitting_parameter (T : ℝ → ℝ) (c s b : ℝ)
    (hT : Differentiable ℝ T) (hc : 0 < c) (hSlope : ∀ t, c ≤ deriv T t)
    (hb : T s ≤ b) :
    ∃! t : ℝ, t ∈ Icc s (s + (b - T s) / c) ∧ T t = b := by
  sorry

/-- Disjoint complete generators define an injective map from old labels into a later cut. -/
theorem null_cut_injective_transport {L X : Type*} (γ : L → ℝ → X) (τ : X → ℝ)
    (c a b : ℝ) (start : L → ℝ) (hc : 0 < c) (hab : a ≤ b)
    (hFirst : ∀ x, τ (γ x (start x)) = a)
    (hDifferentiable : ∀ x, Differentiable ℝ (τ ∘ γ x))
    (hSlope : ∀ x t, c ≤ deriv (τ ∘ γ x) t)
    (hDisjoint : ∀ x y s t, γ x s = γ y t → x = y) :
    ∃ hit : L → ℝ, (∀ x, start x ≤ hit x ∧ τ (γ x (hit x)) = b) ∧
      Function.Injective (fun x => γ x (hit x)) := by
  sorry

end Coelestis.GeneralRelativity
