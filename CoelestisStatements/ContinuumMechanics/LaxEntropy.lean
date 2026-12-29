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
condition for genuinely nonlinear fields), large shocks of systems and the existence of their
Hugoniot curves (weak shocks of systems on a given Hugoniot curve are FL-16.4–FL-16.6 below), the
equivalence with the Kružkov entropy
inequalities or with vanishing-viscosity limits, curved shocks, and the existence and uniqueness of
entropy solutions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/LaxEntropy.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-16 (propositions
FL-16.1 to FL-16.6).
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

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-16.4–FL-16.6 · Lax k-shock conditions for weak shocks of a system

Version: a system `u_t + F(u)_x = 0` with states in a real normed space `E` (for instance
`Fin n → ℝ`), flux `F` with derivative `DF v` at every `v`. The `k`-th characteristic field is an
eigenvalue function `lam` with eigenvector field `r`, `DF v (r v) = lam v • r v`, and `ℓ` is a left
eigenvector of `DF (u 0)` for `lam (u 0)` with `ℓ (r (u 0)) ≠ 0`. A weak `k`-shock family is a curve
`u` with `u 0 = u₋` and tangent `u' 0 = r (u₋)`, and speeds `s`, satisfying the Rankine–Hugoniot
relation `F (u ε) − F (u₋) = s ε • (u ε − u₋)` for `ε` near `0`. Regularity along the curve: `u` and
`s` are differentiable, `u'` is differentiable at `0`, `s'` is continuous at `0`, and the Jacobian
`DF (u ε)`, `lam (u ε)` and `r (u ε)` are differentiable in `ε` at `0`.

* FL-16.4 `hugoniot_speed_derivatives`: `s 0 = lam (u₋)` and `s' 0 = (1/2) (d/dε) lam (u ε)|₀`
  (Lax 1957): the shock speed starts at the characteristic speed with half its rate of change.
* FL-16.5 `lax_k_inequalities_iff`: if the field is genuinely nonlinear at `u₋`
  (`(d/dε) lam (u ε)|₀ ≠ 0`), then for every small `ε ≠ 0` the Lax `k`-inequalities
  `lam (u ε) < s ε < lam (u₋)` hold iff `(d/dε) lam (u ε)|₀ · ε < 0` (the compressive branch).
* FL-16.6 `lax_neighbour_inequalities`: with strict hyperbolicity at `u₋`,
  `lamPrev (u₋) < lam (u₋) < lamNext (u₋)` and `lamNext ∘ u` continuous at `0`, for small `ε` also
  `lamPrev (u₋) < s ε < lamNext (u ε)`.

Not covered: the existence of the Hugoniot curve (implicit function theorem for the
Rankine–Hugoniot relation near `u₋`) and its regularity, which are hypotheses here; the
linearly degenerate fields (contact discontinuities); large shocks.
-/

section LaxKShock

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **FL-16.4 · Speed of weak shocks on the Hugoniot curve (Lax 1957).** Along a Hugoniot curve
of the `k`-th field leaving `u 0` with tangent `r (u 0)`, the shock speed satisfies
`s 0 = lam (u 0)` and `s' 0 = lam₁ / 2`, where `lam₁ = (d/dε) lam (u ε)|₀`. -/
theorem hugoniot_speed_derivatives {F : E → E} {DF : E → E →L[ℝ] E} {lam : E → ℝ} {r : E → E}
    {ℓ : E →L[ℝ] ℝ} {u u' : ℝ → E} {u₂ : E} {s s' : ℝ → ℝ} {A₁ : E →L[ℝ] E} {lam₁ : ℝ} {R₁ : E}
    (hF : ∀ v, HasFDerivAt F (DF v) v)
    (hEig : ∀ v, DF v (r v) = lam v • r v)
    (hLeft : ∀ w, ℓ (DF (u 0) w) = lam (u 0) * ℓ w) (hℓr : ℓ (r (u 0)) ≠ 0)
    (hu : ∀ ε, HasDerivAt u (u' ε) ε) (hu' : HasDerivAt u' u₂ 0) (hTan : u' 0 = r (u 0))
    (hs : ∀ ε, HasDerivAt s (s' ε) ε) (hs' : ContinuousAt s' 0)
    (hRH : ∀ᶠ ε in 𝓝 0, F (u ε) - F (u 0) = s ε • (u ε - u 0))
    (hA : HasDerivAt (fun ε => DF (u ε)) A₁ 0)
    (hLam : HasDerivAt (fun ε => lam (u ε)) lam₁ 0) (hR : HasDerivAt (fun ε => r (u ε)) R₁ 0) :
    s 0 = lam (u 0) ∧ s' 0 = lam₁ / 2 := by
  sorry

/-- **FL-16.5 · Lax k-inequalities for weak shocks of a genuinely nonlinear field.** Under the
hypotheses of FL-16.4 and genuine nonlinearity `lam₁ ≠ 0`, for all small `ε ≠ 0` the Lax
inequalities `lam (u ε) < s ε < lam (u 0)` hold iff `lam₁ * ε < 0`. -/
theorem lax_k_inequalities_iff {F : E → E} {DF : E → E →L[ℝ] E} {lam : E → ℝ} {r : E → E}
    {ℓ : E →L[ℝ] ℝ} {u u' : ℝ → E} {u₂ : E} {s s' : ℝ → ℝ} {A₁ : E →L[ℝ] E} {lam₁ : ℝ} {R₁ : E}
    (hF : ∀ v, HasFDerivAt F (DF v) v)
    (hEig : ∀ v, DF v (r v) = lam v • r v)
    (hLeft : ∀ w, ℓ (DF (u 0) w) = lam (u 0) * ℓ w) (hℓr : ℓ (r (u 0)) ≠ 0)
    (hu : ∀ ε, HasDerivAt u (u' ε) ε) (hu' : HasDerivAt u' u₂ 0) (hTan : u' 0 = r (u 0))
    (hs : ∀ ε, HasDerivAt s (s' ε) ε) (hs' : ContinuousAt s' 0)
    (hRH : ∀ᶠ ε in 𝓝 0, F (u ε) - F (u 0) = s ε • (u ε - u 0))
    (hA : HasDerivAt (fun ε => DF (u ε)) A₁ 0)
    (hLam : HasDerivAt (fun ε => lam (u ε)) lam₁ 0) (hR : HasDerivAt (fun ε => r (u ε)) R₁ 0)
    (hGNL : lam₁ ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] 0, (lam (u ε) < s ε ∧ s ε < lam (u 0)) ↔ lam₁ * ε < 0 := by
  sorry

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **FL-16.6 · The neighbouring Lax inequalities.** If `s` is continuous at `0` with
`s 0 = lam (u 0)`, the field is strictly separated from its neighbours at `u 0`,
`lamPrev (u 0) < lam (u 0) < lamNext (u 0)`, and `lamNext ∘ u` is continuous at `0`, then for all
small `ε`, `lamPrev (u 0) < s ε < lamNext (u ε)`. -/
theorem lax_neighbour_inequalities {u : ℝ → E} {s : ℝ → ℝ} {lam lamPrev lamNext : E → ℝ}
    (hs : ContinuousAt s 0) (hs0 : s 0 = lam (u 0))
    (hPrev : lamPrev (u 0) < lam (u 0)) (hNext : lam (u 0) < lamNext (u 0))
    (hNextc : ContinuousAt (fun ε => lamNext (u ε)) 0) :
    ∀ᶠ ε in 𝓝 0, lamPrev (u 0) < s ε ∧ s ε < lamNext (u ε) := by
  sorry

end LaxKShock

end Coelestis.ContinuumMechanics
