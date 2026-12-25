import CoelestisStatements.RateTheory.InstantonBounceAction
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Existence of the instanton bounce and its action (RT-13)

Theory. For a one-dimensional barrier `V` with two simple turning points `a < b` at energy `E`
(`V(a) = V(b) = E`, `V > E` on `(a, b)`, `V'(a) > 0 > V'(b)`), the Euclidean equation of
motion `m q̈ = V'(q)` (motion in the inverted potential) has a *bounce*: a solution on a finite
imaginary-time interval `[0, 2T]` that leaves `a` at rest, reaches `b` at `τ = T` and returns
to `a`. Its Euclidean action measured from `E` equals the WKB barrier integral
`2 ∫_a^b √(2m(V − E))`.

Setting and assumptions (explicit hypotheses): `m > 0`; `V` differentiable with continuous
derivative (`C¹`); the turning-point and barrier conditions above.

Construction (all derived): a quadratic lower bound `V − E ≥ k (x − a)(b − x)` from the simple
turning points; integrability of the inverse speed `1/√(2(V − E)/m)` on `[a, b]`, so the
half-period `T = ∫_a^b dx / √(2(V − E)/m)` is finite; the time function
`τ(x) = ∫_a^x dx'/√(2(V − E)/m)` is continuous and strictly increasing, and its inverse `q` is
continuous with `q̇ = √(2(V(q) − E)/m)`; then `q̈ = V'(q)/m` in the interior; one-sided
derivatives at the turning point `b` (from the limits of the derivatives) allow the path to be
reflected, `q(τ) = q(2T − τ)` for `τ ≥ T`, giving a solution through `τ = T`.

Main results:
* `bounce_action_eq_twice_wkb_of_interior`: the action identity for any path that solves the
  equation of motion in the open interval and is continuous (with its velocity) up to the ends;
* `exists_bounce`: existence of the bounce (`IsBounce`);
* `bounce_action_of_isBounce` and `exists_bounce_action_eq_twice_wkb`: the bounce exists and
  its Euclidean action is `2 ∫_a^b √(2m(V − E))`, with no path among the hypotheses.

Version: one dimension, finite-time bounce at energy `E` between simple turning points;
the equation of motion holds on the open interval `(0, 2T)` (including the far turning
point `τ = T`), the endpoints are reached continuously.

Not covered here: uniqueness of the bounce (proved in `InstantonContinuumLink`); the zero-energy limit `E → V_min` (infinite period);
fluctuation factors (see `InstantonRateLaplace`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Coelestis.RateTheory

/-- **Bounce action = WKB integral, interior version.** As `bounce_action_eq_twice_wkb`, but the
equation of motion is required only on the open interval `(τ₀, τ₂)`, with `q` and `q'`
continuous on the closed interval. -/
theorem bounce_action_eq_twice_wkb_of_interior (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ)
    (τ₀ τ₁ τ₂ : ℝ) (hm : 0 < m) (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqCont : ContinuousOn q (Icc τ₀ τ₂)) (hq'Cont : ContinuousOn q' (Icc τ₀ τ₂))
    (hqDeriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Ioo τ₀ τ₂, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E)
    (hReach : q τ₁ = b) (hReturn : q τ₂ = a)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    euclideanActionFrom m E V q τ₀ τ₂ = 2 * wkbBarrierIntegral m E V a b := by
  sorry

/-- Quadratic lower bound between two simple turning points:
`V(x) − E ≥ k (x − a)(b − x)` on `[a, b]` for some `k > 0`. -/
theorem barrier_lower_bound (V : ℝ → ℝ) (E a b : ℝ) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ k > 0, ∀ x ∈ Icc a b, k * ((x - a) * (b - x)) ≤ V x - E := by
  sorry

/-- The inverse speed `1/√(2(V − E)/m)` is integrable on `[a, b]` under a quadratic lower bound
`V − E ≥ k (x − a)(b − x)`: it is dominated by `C((x − a)^{−1/2} + (b − x)^{−1/2})`. -/
theorem intervalIntegrable_inv_speed (m E a b k : ℝ) (V : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hk : 0 < k) (hVCont : Continuous V) (hB : V b = E)
    (hLower : ∀ x ∈ Icc a b, k * ((x - a) * (b - x)) ≤ V x - E) :
    IntervalIntegrable (fun x => (Real.sqrt (2 * (V x - E) / m))⁻¹) volume a b := by
  sorry

/-- A bounce of half-period `T` between `a` and `b`: `q` with velocity `q'` solves
`m q̈ = V'(q)` on `(0, 2T)`, is continuous with its velocity on `[0, 2T]`, starts at rest at
`a`, reaches `b` at `τ = T`, returns to `a` at `τ = 2T`, moving out on `[0, T]` and back on
`[T, 2T]`. -/
def IsBounce (m : ℝ) (V : ℝ → ℝ) (a b T : ℝ) (q q' : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Ioo 0 (2 * T), HasDerivAt q (q' τ) τ ∧ HasDerivAt q' (deriv V (q τ) / m) τ) ∧
  ContinuousOn q (Icc 0 (2 * T)) ∧ ContinuousOn q' (Icc 0 (2 * T)) ∧
  q 0 = a ∧ q' 0 = 0 ∧ q T = b ∧ q (2 * T) = a ∧
  (∀ τ ∈ Icc 0 T, 0 ≤ q' τ) ∧ (∀ τ ∈ Icc T (2 * T), q' τ ≤ 0)

/-- **Existence of the bounce.** For a `C¹` barrier with simple turning points `a < b` at
energy `E` there is a bounce: a solution of `m q̈ = V'(q)` that leaves `a` at rest, reaches
`b` and returns, in finite imaginary time `2T`. -/
theorem exists_bounce (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V)) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' := by
  sorry

/-- The Euclidean action (measured from `E`) of any bounce between turning points `a` and `b`
is `2 ∫_a^b √(2m(V − E))`. -/
theorem bounce_action_of_isBounce (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hT : 0 < T)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  sorry

/-- **Bounce action without a path hypothesis.** For a `C¹` barrier with simple turning points
`a < b` at energy `E`, a bounce exists and its Euclidean action (measured from `E`) is the WKB
barrier integral `2 ∫_a^b √(2m(V − E)) dx`. -/
theorem exists_bounce_action_eq_twice_wkb (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V))
    (hA : V a = E) (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x)
    (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' ∧
      euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  sorry

end Coelestis.RateTheory
