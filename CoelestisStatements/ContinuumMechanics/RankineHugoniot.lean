import Mathlib

/-!
# FL-09 · Rankine–Hugoniot jump condition for a scalar conservation law (statement)

**Theory.** A one-dimensional scalar conservation law `u_t + f(u)_x = 0` (for example the inviscid
Burgers equation `f(u) = u²/2`, or a traffic-flow or chromatography model) develops discontinuities
(shocks) in finite time, so solutions are understood in the weak (distributional) sense: `u` is a weak
solution if `∬ (u φ_t + f(u) φ_x) dx dt = 0` for every smooth compactly supported test function `φ`.
Let `u` equal a classical solution `u⁻` to the left of the straight shock line `x = s t` and another
classical solution `u⁺` to its right. The Rankine–Hugoniot theorem: `u` is a weak solution if and only
if, at every point of the shock line, the shock speed `s` and the one-sided values satisfy
`s (u⁺ − u⁻) = f(u⁺) − f(u⁻)`.

**Setting.** Real-valued `u(t, x)` on the whole `(t, x)`-plane, written `u t x`; flux `f : ℝ → ℝ` of
class `C¹`. The weak formulation `IsWeakSolution` uses test functions `φ` that are `C^∞` with compact
support in the plane and the iterated Lebesgue integral `∫ t, ∫ x`; partial derivatives are written
with `deriv` along each coordinate. The profile `shockProfile s uL uR` takes the value `uL t x` for
`x < s t` and `uR t x` for `x ≥ s t` (the value on the line itself does not matter, the line being
Lebesgue-null). Assumptions, all explicit hypotheses:
* `uL`, `uR` are `C¹` on the whole plane (that is, each side is `C¹` up to the shock line, with a
  `C¹` extension across it, the usual meaning of "piecewise `C¹`");
* `uL` satisfies `∂_t uL + ∂_x f(uL) = 0` pointwise on the open left side `x < s t`, and `uR` on the
  open right side `x > s t`.
The one-sided values on the shock at time `t` are `uL t (s t)` and `uR t (s t)`.

Two propositions:
* FL-09.1 `shock_weak_residual`: for every `C¹` compactly supported `φ`, the weak residual equals the
  line integral `∫ φ(t, s t) · (s [u] − [f(u)]) dt` of the jump defect along the shock (`[·]` = right
  minus left value). This is the divergence-theorem computation behind the condition.
* FL-09.2 `rankine_hugoniot`: the profile is a weak solution iff `s [u] = [f(u)]` at every time.

**Not covered here.** Curved shocks `x = σ(t)` (the condition then reads `σ'(t) [u] = [f(u)]`) and
shocks not passing through the origin; weak solutions on a half-plane `t > 0` with initial data;
several shocks or rarefaction waves; systems of conservation laws (the gas-dynamics Rankine–Hugoniot
relations for mass, momentum and energy across a normal shock); the Lax entropy condition (FL-16),
which selects the physically admissible shocks among those satisfying the jump condition; existence
and uniqueness of entropy solutions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/RankineHugoniot.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-09 (propositions
FL-09.1, FL-09.2).
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory Function
open scoped ContDiff

/-- `u` is a weak solution of `u_t + f(u)_x = 0` on the `(t, x)`-plane: for every smooth
compactly supported test function `φ(t, x)`, `∫∫ (u φ_t + f(u) φ_x) dx dt = 0`. -/
def IsWeakSolution (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (u t x * deriv (fun τ => φ τ x) t + f (u t x) * deriv (φ t) x) = 0

/-- The function equal to `uL` left of the line `x = s t` and to `uR` on and right of it. -/
noncomputable def shockProfile (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < s * t then uL t x else uR t x

/-- **Weak residual of a shock profile** (FL-09.1). If `uL` and `uR` are `C¹` classical solutions
of `u_t + f(u)_x = 0` on the left and right of the line `x = s t`, then for every `C¹` compactly
supported test function `φ` the weak residual of the glued profile is the integral along the shock of
`φ` times the jump defect `s (u⁺ − u⁻) − (f(u⁺) − f(u⁻))`. -/
theorem shock_weak_residual (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (φ : ℝ → ℝ → ℝ) (hφ : ContDiff ℝ 1 (uncurry φ)) (hφs : HasCompactSupport (uncurry φ)) :
    ∫ t, ∫ x, (shockProfile s uL uR t x * deriv (fun τ => φ τ x) t +
        f (shockProfile s uL uR t x) * deriv (φ t) x) =
      ∫ t, φ t (s * t) * (s * (uR t (s * t) - uL t (s * t)) -
        (f (uR t (s * t)) - f (uL t (s * t)))) := by
  sorry

/-- **Rankine–Hugoniot jump condition** (FL-09.2). A profile made of `C¹` classical solutions `uL`
left and `uR` right of the shock line `x = s t` is a weak solution of `u_t + f(u)_x = 0` if and only
if `s (u⁺ − u⁻) = f(u⁺) − f(u⁻)` at every point `(t, s t)` of the shock. -/
theorem rankine_hugoniot (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0) :
    IsWeakSolution f (shockProfile s uL uR) ↔
      ∀ t, s * (uR t (s * t) - uL t (s * t)) = f (uR t (s * t)) - f (uL t (s * t)) := by
  sorry

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  sorry

theorem const2_contDiff (c : ℝ) : ContDiff ℝ 1 (uncurry (const2 c)) := by
  sorry

theorem const2_pde (f : ℝ → ℝ) (c : ℝ) (t x : ℝ) :
    deriv (fun τ => const2 c τ x) t + deriv (fun y => f (const2 c t y)) x = 0 := by
  sorry

theorem burgers_shock_speed (a b s : ℝ) (hab : a ≠ b) :
    IsWeakSolution burgers (shockProfile s (const2 a) (const2 b)) ↔ s = (a + b) / 2 := by
  sorry

end Coelestis.ContinuumMechanics
