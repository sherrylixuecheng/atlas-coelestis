import Coelestis.SpecialRelativity.HyperbolicMotion

/-!
# Tests for SR-16 · Hyperbolic motion and Rindler coordinates

1. **The hypotheses can hold together** (the statements are not vacuous): the explicit hyperbolic
   worldline with `c = a = 1` is `C²`, parametrized by proper time, future-directed, has proper
   acceleration of norm `1`, starts at rest at `(0, 1)` and accelerates towards `+x`, so it satisfies
   every hypothesis of SR-16.4 and SR-16.5.
2. **Known answers**: at `τ = 0` the worldline is at `(t, x) = (0, c²/a)`; the Rindler chart sends
   `(ρ, η) = (1, 0)` to `(0, 1)`, which lies in the wedge; `(1, 1)` (with `c = 1`) lies on the wedge
   boundary; the observer with `c = a = 1` sees the event `(0, 1/2)` but never the event `(1, 1)`
   on the horizon.
-/

namespace Coelestis.SpecialRelativity.Test

open Coelestis.SpecialRelativity Real

private theorem contDiff_hyperbolicTime : ContDiff ℝ 2 (hyperbolicTime 1 1) := by
  unfold hyperbolicTime; fun_prop

private theorem contDiff_hyperbolicPos : ContDiff ℝ 2 (hyperbolicPos 1 1) := by
  unfold hyperbolicPos; fun_prop

/-- Test 1: the hypotheses of SR-16.4/SR-16.5 hold together, for the explicit worldline. -/
example : ContDiff ℝ 2 (hyperbolicTime 1 1) ∧ ContDiff ℝ 2 (hyperbolicPos 1 1) ∧
    (∀ τ, -1 ^ 2 * deriv (hyperbolicTime 1 1) τ ^ 2 + deriv (hyperbolicPos 1 1) τ ^ 2 = -1 ^ 2) ∧
    (∀ τ, 0 < deriv (hyperbolicTime 1 1) τ) ∧
    (∀ τ, -1 ^ 2 * deriv (deriv (hyperbolicTime 1 1)) τ ^ 2
      + deriv (deriv (hyperbolicPos 1 1)) τ ^ 2 = 1 ^ 2) ∧
    hyperbolicTime 1 1 0 = 0 ∧ hyperbolicPos 1 1 0 = 1 ^ 2 / 1 ∧
    deriv (hyperbolicPos 1 1) 0 = 0 ∧ 0 < deriv (deriv (hyperbolicPos 1 1)) 0 := by
  have hc : (0 : ℝ) < 1 := one_pos
  refine ⟨contDiff_hyperbolicTime, contDiff_hyperbolicPos,
    fun τ => (hyperbolic_worldline_proper_time hc hc τ).1,
    fun τ => (hyperbolic_worldline_proper_time hc hc τ).2,
    fun τ => (hyperbolic_worldline_proper_acceleration hc hc τ).1, ?_, ?_, ?_, ?_⟩
  · simp [hyperbolicTime]
  · simp [hyperbolicPos]
  · have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 1).div_const 1).cosh.const_mul (1 ^ 2 / 1)
    unfold hyperbolicPos; rw [h.deriv]; simp
  · have hd : deriv (hyperbolicPos 1 1) = fun τ => sinh τ := by
      funext τ
      have h := (hasDerivAt_id' τ).cosh
      have e : hyperbolicPos 1 1 = fun τ => cosh τ := by funext s; simp [hyperbolicPos]
      rw [e, h.deriv]; simp
    rw [hd, (hasDerivAt_id' (0 : ℝ)).sinh.deriv]; simp

/-- Known answer: the worldline starts at `(0, c²/a)`. -/
example (c a : ℝ) : hyperbolicTime c a 0 = 0 ∧ hyperbolicPos c a 0 = c ^ 2 / a := by
  simp [hyperbolicTime, hyperbolicPos]

/-- Known answer: the Rindler chart sends `(1, 0)` to `(t, x) = (0, 1)`. -/
example : rindlerChart 1 1 (1, 0) = (0, 1) := by simp [rindlerChart]

/-- Known answer: `(t, x) = (0, 1)` lies in the wedge. -/
example : ((0 : ℝ), (1 : ℝ)) ∈ rindlerWedge 1 := by simp [rindlerWedge]

/-- Known answer: `(t, x) = (1, 1)` lies on the wedge boundary (`c = 1`). -/
example : ((1 : ℝ), (1 : ℝ)) ∈ frontier (rindlerWedge 1) := by
  rw [frontier_rindlerWedge]; norm_num

/-- Known answer: the event `(0, 1/2)` is seen by the observer with `c = a = 1`. -/
example : ∃ τ, |hyperbolicPos 1 1 τ - 1 / 2| ≤ 1 * (hyperbolicTime 1 1 τ - 0) :=
  (hyperbolic_future_horizon one_pos one_pos 0 (1 / 2)).mpr (by norm_num)

/-- Known answer: the horizon event `(1, 1)` is never seen. -/
example : ¬ ∃ τ, |hyperbolicPos 1 1 τ - 1| ≤ 1 * (hyperbolicTime 1 1 τ - 1) := by
  rw [hyperbolic_future_horizon one_pos one_pos]; norm_num

end Coelestis.SpecialRelativity.Test
