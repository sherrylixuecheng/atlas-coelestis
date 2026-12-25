import CoelestisStatements.RateTheory.InstantonBounceExistence
import CoelestisStatements.RateTheory.InstantonRingPolymer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The bounce, its ring-polymer discretisation, its zero mode and its uniqueness (RT-13)

Theory. The semiclassical instanton rate rests on three facts about the Euclidean bounce
beyond its existence: the discretised (ring-polymer) action of the sampled bounce converges to
the continuum action; the bounce comes in a one-parameter family of time translates with the
same action (the zero mode of the fluctuation operator); and up to that translation the bounce
is unique.

Setting and assumptions (explicit hypotheses): one degree of freedom, mass `m > 0`, a `C¹`
potential `V` with simple turning points `a < b` at energy `E` (`V(a) = V(b) = E`, `V > E` on
`(a, b)`, `V'(a) > 0 > V'(b)`), the bounce in the sense of `IsBounce`.

Contents.
* `sampledPath`: the ring of `N + 1` beads `x_k = q(k Δτ)`, `Δτ = L/(N + 1)`.
* `ringPolymerAction_tendsto` (Riemann sums): for a path `q`, continuous with its velocity on
  `[0, L]`, differentiable inside, with `q(L) = q(0)`, the ring-polymer action of the samples
  with the potential `V − E` tends to `∫_0^L (m q̇²/2 + V(q) − E)` as `N → ∞`. The kinetic
  finite differences are handled by the mean value theorem and uniform continuity of `q̇`.
  `bounce_ringPolymerAction_tendsto`: for a bounce the limit is `2 ∫_a^b √(2m(V − E))`.
* Zero mode. `ringPolymerAction_shift`: the ring-polymer action is invariant under the cyclic
  bead shift (an exact `N`-point symmetry orbit). `euclideanAction_time_shift`: the continuum
  action over a period is invariant under every time translation of a periodic path.
  `bounce_translates_action`: every translate of the periodically continued bounce has action
  `2 ∫_a^b √(2m(V − E))`. `bounce_velocity_jacobi`: for `V` twice differentiable the velocity
  `y = q̇` solves the Jacobi (linearised) equation `m ÿ = V''(q) y`, and
  `bounce_velocity_ne_zero`: it is not identically zero — it is the zero mode.
* Uniqueness. `bounce_time_function`: along any bounce `τ(q(t)) = t` on the way out and
  `τ(q(t)) = 2T − t` on the way back, with `τ(x) = ∫_a^x dx'/√(2(V − E)/m)`.
  `bounce_unique`: two bounces have the same half-period `T = τ(b)` and coincide (position and
  velocity) on `[0, 2T]`; every bounce starting elsewhere is a time translate.

How the prescription treats the zero mode: `ringPolymerImF_asymptotic` (finite `N`) assumes the
barrier Hessian `H` nondegenerate with one negative eigenvalue; the translation mode is then a
small nonzero eigenvalue included in `det H`. Replacing it by the collective-coordinate factor
`√(S₀/2πħ)·βħ` requires the continuum limit of `det H`, which is not proved here.

Not covered: convergence of the ring-polymer Hessian spectrum (the eigenvalue along the
translation direction tending to zero), approximate stationarity of the sampled bounce, the
continuum functional determinant, and the collective-coordinate treatment of the zero mode.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Coelestis.RateTheory

/-! ### Riemann sums: discretised action → continuum action -/

/-- The ring of `N + 1` beads sampled from `q` at the times `k L/(N + 1)`. -/
noncomputable def sampledPath (N : ℕ) (L : ℝ) (q : ℝ → ℝ) : Fin (N + 1) → ℝ :=
  fun k => q ((k : ℕ) * (L / (N + 1)))

theorem sampledPath_succ (N : ℕ) (L : ℝ) (q : ℝ → ℝ) (hPer : q L = q 0) (k : Fin (N + 1)) :
    sampledPath N L q (k + 1) = q (((k : ℕ) + 1) * (L / (N + 1))) := by
  sorry

/-- The ring-polymer action of the samples as a sum over `range (N + 1)`. -/
theorem ringPolymerAction_sampledPath (N : ℕ) (m L : ℝ) (U q : ℝ → ℝ) (hPer : q L = q 0) :
    ringPolymerAction (N + 1) m (L / (N + 1)) U (sampledPath N L q) =
      ∑ k ∈ Finset.range (N + 1),
        (m * (q (((k : ℝ) + 1) * (L / (N + 1))) - q ((k : ℝ) * (L / (N + 1)))) ^ 2 /
          (2 * (L / (N + 1))) + L / (N + 1) * U (q ((k : ℝ) * (L / (N + 1))))) := by
  sorry

/-- **Discretised action → continuum action.** For a closed path `q` (`q(L) = q(0)`) that is
continuous with its velocity `q'` on `[0, L]` and has derivative `q'` inside, the ring-polymer
action of `N + 1` samples with potential `V − E` tends to the Euclidean action as `N → ∞`. -/
theorem ringPolymerAction_tendsto (m E L : ℝ) (V q q' : ℝ → ℝ) (hL : 0 < L)
    (hVCont : Continuous V) (hqCont : ContinuousOn q (Icc 0 L))
    (hq'Cont : ContinuousOn q' (Icc 0 L)) (hqDeriv : ∀ τ ∈ Ioo 0 L, HasDerivAt q (q' τ) τ)
    (hPer : q L = q 0) :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (L / (N + 1)) (fun x => V x - E)
      (sampledPath N L q)) atTop (𝓝 (euclideanActionFrom m E V q 0 L)) := by
  sorry

/-- **The sampled bounce.** The ring-polymer action of `N + 1` beads sampled from a bounce of
period `2T` (step `Δτ = 2T/(N + 1)`, potential measured from `E`) tends to
`2 ∫_a^b √(2m(V − E))`, the bounce action. -/
theorem bounce_ringPolymerAction_tendsto (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (2 * T / (N + 1)) (fun x => V x - E)
      (sampledPath N (2 * T) q)) atTop (𝓝 (2 * wkbBarrierIntegral m E V a b)) := by
  sorry

/-- **Exact discrete symmetry.** The ring-polymer action is invariant under the cyclic shift of
the bead labels, `x_k ↦ x_{k+j}`. -/
theorem ringPolymerAction_shift (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ) (q : Fin N → ℝ)
    (j : Fin N) :
    ringPolymerAction N m Δτ V (fun k => q (k + j)) = ringPolymerAction N m Δτ V q := by
  sorry

/-- **Continuum time-translation invariance.** For a path periodic with period `L`, the
Euclidean action over one period is unchanged by every time translation `τ ↦ τ + c`. -/
theorem euclideanAction_time_shift (m E L c : ℝ) (V p : ℝ → ℝ) (hPer : Function.Periodic p L) :
    euclideanActionFrom m E V (fun τ => p (τ + c)) 0 L = euclideanActionFrom m E V p 0 L := by
  sorry

/-- The periodic continuation of a path given on `[0, L)`. -/
noncomputable def periodicContinuation (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) : ℝ → ℝ :=
  fun τ => q (toIcoMod hL 0 τ)

theorem periodicContinuation_periodic (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) :
    Function.Periodic (periodicContinuation L hL q) L := by
  sorry

theorem periodicContinuation_eq (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) (τ : ℝ) (hτ : τ ∈ Ico 0 L) :
    periodicContinuation L hL q τ = q τ := by
  sorry

/-- **The translation family of the bounce.** Every time translate of the periodically
continued bounce has, over one period, the bounce action `2 ∫_a^b √(2m(V − E))`. -/
theorem bounce_translates_action (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V
      (fun τ => periodicContinuation (2 * T) (by linarith) q (τ + c)) 0 (2 * T) =
      2 * wkbBarrierIntegral m E V a b := by
  sorry

/-- **The velocity is a Jacobi field.** If `V'` is differentiable with derivative `V''`, the
velocity `y = q̇` of a bounce solves the linearised equation `m ÿ = V''(q) y`: `y` has
derivative `z = V'(q)/m`, and `z` has derivative `V''(q) y / m`. -/
theorem bounce_velocity_jacobi (m a b T : ℝ) (V V'' q q' : ℝ → ℝ)
    (hV2 : ∀ x, HasDerivAt (deriv V) (V'' x) x) (hBounce : IsBounce m V a b T q q') :
    ∀ τ ∈ Ioo 0 (2 * T), HasDerivAt q' (deriv V (q τ) / m) τ ∧
      HasDerivAt (fun σ => deriv V (q σ) / m) (V'' (q τ) * q' τ / m) τ := by
  sorry

/-- The zero mode is nontrivial: the bounce velocity does not vanish identically on `(0, T)`. -/
theorem bounce_velocity_ne_zero (m a b T : ℝ) (V q q' : ℝ → ℝ) (hab : a < b) (hT : 0 < T)
    (hBounce : IsBounce m V a b T q q') : ∃ τ ∈ Ioo 0 T, q' τ ≠ 0 := by
  sorry

/-- Energy conservation along a bounce: `m q̇²/2 = V(q) − E` on `[0, 2T]`. -/
theorem isBounce_energy (m E a b T : ℝ) (V q q' : ℝ → ℝ)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hBounce : IsBounce m V a b T q q')
    (hm : 0 < m) :
    ∀ τ ∈ Icc 0 (2 * T), m / 2 * q' τ ^ 2 = V (q τ) - E := by
  sorry

/-- A function with zero derivative inside `[s, u]` and continuous on it is constant there. -/
theorem eq_of_hasDerivAt_zero (f : ℝ → ℝ) (s u : ℝ) (hCont : ContinuousOn f (Icc s u))
    (hDeriv : ∀ x ∈ Ioo s u, HasDerivAt f 0 x) : ∀ x ∈ Icc s u, f x = f s := by
  sorry

/-- A solution of `m q̈ = V'(q)` cannot rest on an open time interval at a point where
`V' ≠ 0`. -/
theorem no_rest_interval (m c s u : ℝ) (V q q' : ℝ → ℝ) (hm : m ≠ 0) (hSlope : deriv V c ≠ 0)
    (hlt : s < u)
    (hDer : ∀ τ ∈ Ioo s u, HasDerivAt q (q' τ) τ ∧ HasDerivAt q' (deriv V (q τ) / m) τ)
    (hConst : ∀ τ ∈ Ioo s u, q τ = c) : False := by
  sorry

/-- Along a bounce the path is monotone on each half and stays strictly inside `(a, b)` at
interior times. -/
theorem isBounce_mem (m a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hT : 0 < T)
    (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) (hBounce : IsBounce m V a b T q q') :
    (∀ t ∈ Icc 0 (2 * T), q t ∈ Icc a b) ∧ (∀ t ∈ Ioo 0 T, q t ∈ Ioo a b) ∧
      (∀ t ∈ Ioo T (2 * T), q t ∈ Ioo a b) := by
  sorry

/-- The time function `τ(x) = ∫_a^x dx'/√(2(V − E)/m)`. -/
noncomputable def bounceTimeFunction (m E : ℝ) (V : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ y in a..x, (Real.sqrt (2 * (V y - E) / m))⁻¹

/-- Properties of the time function: `τ(a) = 0`, continuous and strictly increasing on
`[a, b]`, derivative `1/√(2(V − E)/m)` inside. -/
theorem bounceTimeFunction_props (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    bounceTimeFunction m E V a a = 0 ∧ ContinuousOn (bounceTimeFunction m E V a) (Icc a b) ∧
      StrictMonoOn (bounceTimeFunction m E V a) (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt (bounceTimeFunction m E V a)
        (Real.sqrt (2 * (V x - E) / m))⁻¹ x := by
  sorry

/-- **The bounce runs on the time function.** Along any bounce, `τ(q(t)) = t` on the way out
and `τ(q(t)) = 2T − t` on the way back. -/
theorem bounce_time_function (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0)
    (hBounce : IsBounce m V a b T q q') :
    (∀ t ∈ Icc 0 T, bounceTimeFunction m E V a (q t) = t) ∧
      (∀ t ∈ Icc T (2 * T), bounceTimeFunction m E V a (q t) = 2 * T - t) := by
  sorry

/-- **Uniqueness of the bounce.** Two bounces between the same simple turning points have the
same half-period, `T = ∫_a^b dx/√(2(V − E)/m)`, and coincide in position and velocity on
`[0, 2T]`. A bounce leaving `a` at another time `τ₀` is the time translate by `τ₀`. -/
theorem bounce_unique (m E a b T₁ T₂ : ℝ) (V q₁ q₁' q₂ q₂' : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) (hBounce₁ : IsBounce m V a b T₁ q₁ q₁')
    (hBounce₂ : IsBounce m V a b T₂ q₂ q₂') :
    T₁ = bounceTimeFunction m E V a b ∧ T₁ = T₂ ∧
      ∀ τ ∈ Icc 0 (2 * T₁), q₁ τ = q₂ τ ∧ q₁' τ = q₂' τ := by
  sorry

end Coelestis.RateTheory
