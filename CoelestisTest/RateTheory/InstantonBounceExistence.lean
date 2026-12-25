import Coelestis.RateTheory.InstantonBounceExistence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# RT-13 · Bounce existence for the inverted-parabola barrier

Barrier `V(x) = 1 − x²/2`, `m = 1`, `E = 1/2`, turning points `∓1` with `V'(−1) = 1 > 0`
and `V'(1) = −1 < 0`. The hypotheses of `exists_bounce_action_eq_twice_wkb` hold, so a bounce
exists, and its action is `2 · ∫_{-1}^{1} √(1 − x²) dx = π` (computed independently with
`integral_sqrt_one_sub_sq`).
-/

set_option autoImplicit false

open Set Real

namespace Coelestis.RateTheory.Test

/-- Inverted-parabola barrier `V(x) = 1 − x²/2`. -/
noncomputable def parabolaV : ℝ → ℝ := fun x => 1 - x ^ 2 / 2

theorem parabolaV_hasDerivAt (x : ℝ) : HasDerivAt parabolaV (-x) x := by
  have hBase := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
  unfold parabolaV
  convert hBase using 1
  norm_num

theorem deriv_parabolaV : deriv parabolaV = fun x => -x :=
  funext fun x => (parabolaV_hasDerivAt x).deriv

/-- Known answer: the WKB integral of the parabola barrier is `π/2`. -/
theorem parabola_wkb_value : wkbBarrierIntegral 1 (1 / 2) parabolaV (-1) 1 = π / 2 := by
  unfold wkbBarrierIntegral parabolaV
  rw [← integral_sqrt_one_sub_sq]
  congr 1
  funext x
  congr 1
  ring

/-- Witness and known answer: the parabola barrier has a bounce, of action `π`. -/
theorem parabola_bounce_exists :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce 1 parabolaV (-1) 1 T q q' ∧
      euclideanActionFrom 1 (1 / 2) parabolaV q 0 (2 * T) = π := by
  obtain ⟨T, hT, q, q', hB, hAct⟩ := exists_bounce_action_eq_twice_wkb 1 (1 / 2) (-1) 1
    parabolaV one_pos (by norm_num)
    (fun x => (parabolaV_hasDerivAt x).differentiableAt)
    (by rw [deriv_parabolaV]; exact continuous_neg)
    (by norm_num [parabolaV]) (by norm_num [parabolaV])
    (fun x hx => by
      simp only [parabolaV]
      have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      linarith)
    (by rw [deriv_parabolaV]; norm_num) (by rw [deriv_parabolaV]; norm_num)
  refine ⟨T, hT, q, q', hB, ?_⟩
  rw [hAct, parabola_wkb_value]
  ring

end Coelestis.RateTheory.Test
