import Mathlib

/-!
# SR-16 · Hyperbolic motion under constant proper acceleration and Rindler coordinates (statement)

**Theory.** A particle with constant proper acceleration `a` in special relativity (Born 1909)
moves on a hyperbola in the `(t, x)` plane, `x² - c²t² = c⁴/a²`, with `t = (c/a) sinh(aτ/c)` and
`x = (c²/a) cosh(aτ/c)` in terms of its proper time `τ`; conversely every worldline of constant
proper acceleration is such a hyperbola (shifted and boosted). The family of these hyperbolae gives the
Rindler chart `(t, x) = ((ρ/c) sinh(aη/c), ρ cosh(aη/c))` of the right wedge `|ct| < x`, in which
the flat metric reads `ds² = -(aρ/c)² dη² + dρ²`. The wedge is bounded by the null lines `x = |ct|`,
which act as horizons for the accelerated observer.

**Setting.** 1+1 Minkowski space `ℝ × ℝ` with coordinates `(t, x)` and metric `-c² dt² + dx²`,
`c > 0`; acceleration `a > 0` towards `+x`. Worldlines are pairs of functions `t x : ℝ → ℝ` of proper
time, of class `C²`, with Mathlib's `deriv` for derivatives. The metric pullback is stated for the
Fréchet derivative (`fderiv`) of the chart as a map `ℝ × ℝ → ℝ × ℝ` with coordinates `(ρ, η)`.

**Units.** The catalogue's draft formula `(x, t) = (ρ cosh(aη), ρ sinh(aη))` with
`ds² = -ρ²a² dη² + dρ²` is the `c = 1` form. With `c` kept (as in the worldline formula), the chart is
`x = ρ cosh(aη/c)`, `t = (ρ/c) sinh(aη/c)` and the metric is `-(aρ/c)² dη² + dρ²`; this file uses that
form, which reduces to the draft at `c = 1`.

**Assumptions.** Constant proper acceleration means the four-acceleration has constant Minkowski
norm `a²`; uniqueness additionally needs the initial event, rest, and the direction of the
acceleration (`ẍ(0) > 0`), since the norm alone does not fix its sign. A signal is any causal
connection: `|Δx| ≤ c Δt` with `Δt` measured forward.

**Not covered here.** 3+1 dimensions (transverse coordinates are inert), the Rindler chart of the
other wedges, Born-rigid motion of extended bodies, the Unruh effect, the general-relativistic
reading of Rindler space as a uniform gravitational field, and the global geometric definition of an
event horizon as the boundary of the causal past of a worldline (here: which events can and cannot
exchange signals with the observer, and the wedge boundary).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/HyperbolicMotion.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-16 (propositions
SR-16.1 … SR-16.11).
-/

namespace Coelestis.SpecialRelativity

open Real Filter Topology

/-- Time coordinate of the uniformly accelerated worldline, proper time `τ`:
`t(τ) = (c/a) sinh(aτ/c)`. -/
noncomputable def hyperbolicTime (c a τ : ℝ) : ℝ := c / a * sinh (a * τ / c)

/-- Space coordinate of the uniformly accelerated worldline: `x(τ) = (c²/a) cosh(aτ/c)`. -/
noncomputable def hyperbolicPos (c a τ : ℝ) : ℝ := c ^ 2 / a * cosh (a * τ / c)

/-- The right Rindler wedge `{(t, x) | |ct| < x}`. -/
def rindlerWedge (c : ℝ) : Set (ℝ × ℝ) := {q | |c * q.1| < q.2}

/-- The Rindler chart `(ρ, η) ↦ (t, x) = ((ρ/c) sinh(aη/c), ρ cosh(aη/c))`. -/
noncomputable def rindlerChart (c a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / c * sinh (a * p.2 / c), p.1 * cosh (a * p.2 / c))

/-- The Minkowski bilinear form `-c² t₁ t₂ + x₁ x₂` on `ℝ × ℝ` (coordinates `(t, x)`). -/
def minkowskiForm (c : ℝ) (v w : ℝ × ℝ) : ℝ := -c ^ 2 * v.1 * w.1 + v.2 * w.2

/-! ### The explicit hyperbolic worldline -/

/-- **SR-16.1 · The worldline lies on a hyperbola.** `x(τ)² - c² t(τ)² = c⁴/a²`. -/
theorem hyperbolic_worldline_on_hyperbola (c a τ : ℝ) :
    hyperbolicPos c a τ ^ 2 - c ^ 2 * hyperbolicTime c a τ ^ 2 = c ^ 4 / a ^ 2 := by
  sorry

/-- **SR-16.2 · `τ` is proper time.** The four-velocity `(ṫ, ẋ)` has Minkowski norm
`-c² ṫ² + ẋ² = -c²` and is future-directed (`ṫ > 0`). -/
theorem hyperbolic_worldline_proper_time {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    -c ^ 2 * deriv (hyperbolicTime c a) τ ^ 2 + deriv (hyperbolicPos c a) τ ^ 2 = -c ^ 2 ∧
      0 < deriv (hyperbolicTime c a) τ := by
  sorry

/-- **SR-16.3 · Constant proper acceleration.** The four-acceleration `(ẗ, ẍ)` has constant
Minkowski norm `-c² ẗ² + ẍ² = a²` and is Minkowski-orthogonal to the four-velocity. -/
theorem hyperbolic_worldline_proper_acceleration {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    -c ^ 2 * deriv (deriv (hyperbolicTime c a)) τ ^ 2
        + deriv (deriv (hyperbolicPos c a)) τ ^ 2 = a ^ 2 ∧
      -c ^ 2 * deriv (hyperbolicTime c a) τ * deriv (deriv (hyperbolicTime c a)) τ
        + deriv (hyperbolicPos c a) τ * deriv (deriv (hyperbolicPos c a)) τ = 0 := by
  sorry

/-! ### Uniqueness: every worldline of constant proper acceleration is hyperbolic -/

/-- **SR-16.4 · Every worldline of constant proper acceleration is hyperbolic.** A `C²` worldline
`τ ↦ (t, x)` parametrized by proper time (`-c² ṫ² + ẋ² = -c²`, `ṫ > 0`) whose four-acceleration has
constant norm `a²` is, for some sign `b = ±a`, rapidity offset `θ₀` and event `(t₀, x₀)`,
`t = t₀ + (c/b) sinh(θ₀ + bτ/c)`, `x = x₀ + (c²/b) cosh(θ₀ + bτ/c)`. -/
theorem constant_proper_acceleration_classification {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {t x : ℝ → ℝ} (hSmoothT : ContDiff ℝ 2 t) (hSmoothX : ContDiff ℝ 2 x)
    (hProper : ∀ τ, -c ^ 2 * deriv t τ ^ 2 + deriv x τ ^ 2 = -c ^ 2)
    (hFuture : ∀ τ, 0 < deriv t τ)
    (hAccel : ∀ τ, -c ^ 2 * deriv (deriv t) τ ^ 2 + deriv (deriv x) τ ^ 2 = a ^ 2) :
    ∃ b θ₀ t₀ x₀ : ℝ, (b = a ∨ b = -a) ∧
      ∀ τ, t τ = t₀ + c / b * sinh (θ₀ + b * τ / c) ∧
        x τ = x₀ + c ^ 2 / b * cosh (θ₀ + b * τ / c) := by
  sorry

/-- **SR-16.5 · Uniqueness from rest.** If in addition the worldline starts at rest at
`(t, x) = (0, c²/a)` and accelerates towards `+x` (`ẍ(0) > 0`), it is the explicit hyperbolic
worldline `t = (c/a) sinh(aτ/c)`, `x = (c²/a) cosh(aτ/c)`. -/
theorem constant_proper_acceleration_unique {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {t x : ℝ → ℝ} (hSmoothT : ContDiff ℝ 2 t) (hSmoothX : ContDiff ℝ 2 x)
    (hProper : ∀ τ, -c ^ 2 * deriv t τ ^ 2 + deriv x τ ^ 2 = -c ^ 2)
    (hFuture : ∀ τ, 0 < deriv t τ)
    (hAccel : ∀ τ, -c ^ 2 * deriv (deriv t) τ ^ 2 + deriv (deriv x) τ ^ 2 = a ^ 2)
    (hStartT : t 0 = 0) (hStartX : x 0 = c ^ 2 / a) (hAtRest : deriv x 0 = 0)
    (hAccelRight : 0 < deriv (deriv x) 0) :
    t = hyperbolicTime c a ∧ x = hyperbolicPos c a := by
  sorry

/-! ### The Rindler chart -/

/-- **SR-16.6 · The Rindler chart covers the right wedge.** `(ρ, η) ↦ ((ρ/c) sinh(aη/c), ρ cosh(aη/c))`
is a bijection from `{ρ > 0} × ℝ` onto the wedge `{(t, x) | |ct| < x}`. -/
theorem rindlerChart_bijOn {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Set.BijOn (rindlerChart c a) {p | 0 < p.1} (rindlerWedge c) := by
  sorry

/-- **SR-16.7 · Rindler metric.** The Rindler chart pulls the Minkowski metric `-c² dt² + dx²` back
to `ds² = -(aρ/c)² dη² + dρ²`: for tangent vectors `v = (dρ, dη)`, `w`, the Minkowski product of
the derivative images is `-(aρ/c)² v_η w_η + v_ρ w_ρ`. With `c = 1` this is `-a²ρ² dη² + dρ²`. -/
theorem rindlerChart_pullback {c a : ℝ} (hc : 0 < c) (p v w : ℝ × ℝ) :
    minkowskiForm c (fderiv ℝ (rindlerChart c a) p v) (fderiv ℝ (rindlerChart c a) p w) =
      -(a * p.1 / c) ^ 2 * v.2 * w.2 + v.1 * w.1 := by
  sorry

/-- **SR-16.8 · Rindler observers.** The Rindler coordinate line `ρ = c²/a` is the hyperbolic
worldline, with `η` its proper time. -/
theorem rindlerChart_hyperbolic {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (τ : ℝ) :
    rindlerChart c a (c ^ 2 / a, τ) = (hyperbolicTime c a τ, hyperbolicPos c a τ) := by
  sorry

/-! ### Horizons -/

/-- **SR-16.9 · Future horizon.** A signal (any causal curve, in particular light) from the event
`(tₑ, xₑ)` can reach the uniformly accelerated observer at some proper time iff `ctₑ < xₑ`.
Events on or beyond the null line `x = ct` are never seen. -/
theorem hyperbolic_future_horizon {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (tₑ xₑ : ℝ) :
    (∃ τ, |hyperbolicPos c a τ - xₑ| ≤ c * (hyperbolicTime c a τ - tₑ)) ↔ c * tₑ < xₑ := by
  sorry

/-- **SR-16.10 · Past horizon.** The uniformly accelerated observer can send a signal to the event
`(tₑ, xₑ)` iff `-xₑ < ctₑ`. Events on or behind the null line `x = -ct` are never reached. -/
theorem hyperbolic_past_horizon {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (tₑ xₑ : ℝ) :
    (∃ τ, |xₑ - hyperbolicPos c a τ| ≤ c * (tₑ - hyperbolicTime c a τ)) ↔ -xₑ < c * tₑ := by
  sorry

/-- **SR-16.11 · The wedge is bounded by null lines.** The topological boundary of the right wedge
`{|ct| < x}` is the set of events with `x ≥ 0` and `-c² t² + x² = 0`, the two half null lines
`x = |ct|`. -/
theorem frontier_rindlerWedge {c : ℝ} :
    frontier (rindlerWedge c) = {q : ℝ × ℝ | 0 ≤ q.2 ∧ -c ^ 2 * q.1 ^ 2 + q.2 ^ 2 = 0} := by
  sorry

end Coelestis.SpecialRelativity
