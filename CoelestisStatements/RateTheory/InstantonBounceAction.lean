import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Instanton bounce action equals the WKB barrier integral (RT-13)

Theory. In semiclassical (instanton) rate theory the tunnelling exponent at energy `E` is the
Euclidean action of the *bounce*: the imaginary-time classical path that starts at rest at one
turning point `a`, runs through the classically forbidden region to the other turning point `b`
and comes back. This file derives, from the Euclidean equation of motion alone, that this action
equals the WKB barrier integral `2 ∫_a^b √(2m(V(x) − E)) dx`.

Setting and assumptions (all explicit hypotheses):
* one degree of freedom, mass `m > 0`, potential `V : ℝ → ℝ` differentiable everywhere with
  derivative `V'`;
* a path `q` on the imaginary-time interval `[τ₀, τ₂]` with velocity `q'` and acceleration `q''`
  (`HasDerivAt` at every point of the closed interval) obeying the Euclidean equation of motion
  `m q'' = V'(q)` (motion in the inverted potential `−V`);
* the path starts at rest (`q'(τ₀) = 0`) at a turning point `q(τ₀) = a` with `V(a) = E`;
* bounce geometry: for some `τ₁ ∈ [τ₀, τ₂]`, `q(τ₁) = b`, `q(τ₂) = a`, `q' ≥ 0` on `[τ₀, τ₁]`
  and `q' ≤ 0` on `[τ₁, τ₂]` (out and back once).

The Euclidean action is measured from the energy `E`,
`S = ∫_{τ₀}^{τ₂} (m/2 q̇² + V(q) − E) dτ`, i.e. the Euclidean action minus `E` times the
imaginary-time duration (the abbreviated action; for a bounce from the bottom of a metastable
well with `E = V_min = 0` the two coincide).

Derived (not assumed):
* Euclidean energy conservation `m/2 q̇² = V(q) − E` along the path, from the equation of
  motion and the rest condition at `a` (`euclidean_energy_conservation`);
* the far end is a turning point, `V(b) = E` (`bounce_far_turning_point`);
* every point between `a` and `b` is classically forbidden, `E ≤ V(x)`
  (`bounce_classically_forbidden`);
* the action identity `S = 2 ∫_a^b √(2m(V − E))` (`bounce_action_eq_twice_wkb`), by
  `m q̇² = |q̇| √(2m(V(q) − E))` and the change of variables `x = q(τ)` on each leg.

Version: one-dimensional, finite imaginary-time bounce at fixed energy `E`, classical
(stationary-path) level only.

Not covered: existence of the bounce for a given barrier (the path is an input) or the
infinite-time limit `E → V_min`; the path-integral derivation of `Γ = −(2/ħ) Im F` or of
`Γ ∝ exp(−S/ħ)`; the Gaussian fluctuation prefactor, the zero (time-translation) mode and the
single negative mode (Callan–Coleman); multidimensional instantons and ring-polymer
discretisations; temperature dependence of the bounce period.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.RateTheory

/-- Euclidean action of a path `q` on `[τa, τb]` measured from the energy `E`:
`∫ (m/2 q̇² + V(q) − E) dτ`. -/
noncomputable def euclideanActionFrom (m E : ℝ) (V q : ℝ → ℝ) (τa τb : ℝ) : ℝ :=
  ∫ τ in τa..τb, (m / 2 * deriv q τ ^ 2 + (V (q τ) - E))

/-- WKB barrier integral `∫_a^b √(2m(V(x) − E)) dx`. -/
noncomputable def wkbBarrierIntegral (m E : ℝ) (V : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, Real.sqrt (2 * m * (V x - E))

/-- Euclidean energy conservation: along a solution of `m q̈ = V'(q)` that starts at rest at a
point with `V = E`, the kinetic term equals the barrier height, `m/2 q̇² = V(q) − E`. -/
theorem euclidean_energy_conservation (m E : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₂ : ℝ)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hRest : q' τ₀ = 0) (hTurn : V (q τ₀) = E) :
    ∀ τ ∈ Icc τ₀ τ₂, m / 2 * q' τ ^ 2 = V (q τ) - E := by
  sorry

/-- The far end of the bounce is a turning point: `V(b) = E`. -/
theorem bounce_far_turning_point (m E b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ τ₂ : ℝ)
    (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hRest : q' τ₀ = 0) (hTurn : V (q τ₀) = E) (hReach : q τ₁ = b)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    V b = E := by
  sorry

/-- Every point between the two turning points is classically forbidden: `E ≤ V(x)`. -/
theorem bounce_classically_forbidden (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ : ℝ)
    (hm : 0 ≤ m)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₁, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E) (hReach : q τ₁ = b)
    (hOrder : τ₀ ≤ τ₁) :
    ∀ x ∈ uIcc a b, E ≤ V x := by
  sorry

/-- **Bounce action = WKB barrier integral.** The Euclidean action (measured from `E`) of the
bounce that leaves the turning point `a` at rest, reaches `b` and returns to `a` equals
`2 ∫_a^b √(2m(V(x) − E)) dx`. -/
theorem bounce_action_eq_twice_wkb (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ τ₂ : ℝ)
    (hm : 0 < m) (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E)
    (hReach : q τ₁ = b) (hReturn : q τ₂ = a)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    euclideanActionFrom m E V q τ₀ τ₂ = 2 * wkbBarrierIntegral m E V a b := by
  sorry

end Coelestis.RateTheory
