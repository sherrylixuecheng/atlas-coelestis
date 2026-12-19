import CoelestisStatements.ContinuumMechanics.RankineHugoniot

/-!
# FL-16 · Lax entropy condition for shocks of a scalar conservation law (statement)

**Theory.** The Rankine–Hugoniot condition (FL-09) does not determine a weak solution uniquely: a
jump from `u⁻` to `u⁺` moving at the secant speed `s = (f(u⁺) − f(u⁻)) / (u⁺ − u⁻)` is always a weak
solution of `u_t + f(u)_x = 0`, but only some of these shocks are physical. Lax's entropy condition
keeps a shock exactly when characteristics run into it from both sides,
`f′(u⁺) < s < f′(u⁻)`: the characteristic speed `f′(u⁻)` behind the shock exceeds the shock speed,
which exceeds the characteristic speed `f′(u⁺)` ahead of it. For a strictly convex flux this happens
if and only if the solution jumps down across the shock, `u⁻ > u⁺`. For the inviscid Burgers
equation `f(u) = u²/2` an admissible shock is therefore a downward step; an upward step must instead
open into a rarefaction fan.

**Setting.** Scalar flux `f : ℝ → ℝ`, strictly convex on the whole line (`StrictConvexOn ℝ univ f`)
and of class `C¹`; `f′` is `deriv f`. The left and right states `uL`, `uR` (written `u⁻`, `u⁺` above)
are distinct real numbers. Three propositions:
* FL-16.1 `shock_speed_eq_slope`: under the hypotheses of FL-09 (`C¹` flux, `C¹` states `uL`, `uR`
  on the plane solving the equation classically on the open left and right of the line `x = s t`), if
  the glued profile `shockProfile s uL uR` is a weak solution (`IsWeakSolution`, from FL-09) and the
  one-sided values at time `t` differ, then `s` is the secant slope of `f` between them.
* FL-16.2 `lax_condition_iff`: for numbers `uL ≠ uR` and a speed `s` with
  `s (uR − uL) = f(uR) − f(uL)` (the Rankine–Hugoniot relation), Lax's condition
  `deriv f uR < s ∧ s < deriv f uL` holds iff `uR < uL`. Proof: the mean value theorem gives a
  point `c` strictly between the states with `f′(c) = s`, and `f′` is strictly increasing.
* FL-16.3 `lax_entropy_shock`: the same equivalence for an actual shock profile that is a weak
  solution, at any time `t` where the one-sided values `uL t (s t)`, `uR t (s t)` differ.

**Not covered here.** Fluxes that are not convex (Oleinik's chord condition, the general Lax
condition for genuinely nonlinear fields), systems of conservation laws (Lax's `k`-shock condition
`λ_k(u⁺) < s < λ_k(u⁻)` with the neighbouring inequalities), the equivalence with the Kružkov entropy
inequalities or with vanishing-viscosity limits, curved shocks, and the existence and uniqueness of
entropy solutions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/LaxEntropy.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-16 (propositions
FL-16.1, FL-16.2, FL-16.3).
-/

namespace Coelestis.ContinuumMechanics

open Function Set

/-- **Shock speed is the secant slope** (FL-16.1). A shock profile built from `C¹` classical
solutions that is a weak solution moves, at any time `t` where its one-sided values differ, with
speed `s = (f(u⁺) − f(u⁻)) / (u⁺ − u⁻)`. -/
theorem shock_speed_eq_slope (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (hweak : IsWeakSolution f (shockProfile s uL uR)) (t : ℝ)
    (hjump : uL t (s * t) ≠ uR t (s * t)) :
    s = (f (uR t (s * t)) - f (uL t (s * t))) / (uR t (s * t) - uL t (s * t)) := by
  sorry

/-- **Lax entropy condition for a convex flux** (FL-16.2). If `f` is strictly convex and `C¹`, the
states `uL ≠ uR` and the speed `s` satisfy the Rankine–Hugoniot relation, then
`f′(uR) < s < f′(uL)` holds exactly when the shock jumps down, `uR < uL`. -/
theorem lax_condition_iff (f : ℝ → ℝ) (hconv : StrictConvexOn ℝ univ f) (hf : ContDiff ℝ 1 f)
    (uL uR s : ℝ) (hne : uL ≠ uR) (hRH : s * (uR - uL) = f uR - f uL) :
    (deriv f uR < s ∧ s < deriv f uL) ↔ uR < uL := by
  sorry

/-- **Admissible shocks of a convex conservation law** (FL-16.3). Under the hypotheses of FL-09 and
a strictly convex flux, if the shock profile is a weak solution then, at any time `t` where its
one-sided values differ, Lax's condition `f′(u⁺) < s < f′(u⁻)` holds iff `u⁺ < u⁻`. -/
theorem lax_entropy_shock (f : ℝ → ℝ) (hconv : StrictConvexOn ℝ univ f) (s : ℝ)
    (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (hweak : IsWeakSolution f (shockProfile s uL uR)) (t : ℝ)
    (hjump : uL t (s * t) ≠ uR t (s * t)) :
    (deriv f (uR t (s * t)) < s ∧ s < deriv f (uL t (s * t))) ↔
      uR t (s * t) < uL t (s * t) := by
  sorry

theorem burgers_lax_iff (a b : ℝ) (hab : a ≠ b) :
    (b < (a + b) / 2 ∧ (a + b) / 2 < a) ↔ b < a := by
  sorry

end Coelestis.ContinuumMechanics
