import Coelestis.RateTheory.InstantonBounceAction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# RT-13 · Bounce in the inverted-parabola barrier

Barrier `V(x) = 1 − x²/2`, mass `m = 1`, energy `E = 1/2`, turning points `∓1`. The Euclidean
equation `q̈ = V'(q) = −q` has the bounce `q(τ) = −cos τ` on `[0, 2π]`, out on `[0, π]` and back
on `[π, 2π]`. We check that all hypotheses of the headline theorem hold for it, compute the
WKB integral `∫_{-1}^{1} √(1 − x²) dx = π/2`, and compute the Euclidean action directly
(`∫_0^{2π} sin² τ dτ = π`), which agrees with the theorem's `2 · π/2`.
-/

set_option autoImplicit false

open Set Real

namespace Coelestis.RateTheory.Test

/-- Inverted-parabola barrier `V(x) = 1 − x²/2`. -/
noncomputable def barrierV : ℝ → ℝ := fun x => 1 - x ^ 2 / 2

theorem barrierV_hasDerivAt (x : ℝ) : HasDerivAt barrierV (-x) x := by
  have hBase := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
  unfold barrierV
  convert hBase using 1
  norm_num

/-- Witness: the inverted-parabola bounce satisfies every hypothesis of
`bounce_action_eq_twice_wkb`, and the theorem gives its action. -/
theorem parabola_bounce_action :
    euclideanActionFrom 1 (1 / 2) barrierV (fun τ => -cos τ) 0 (2 * π) =
      2 * wkbBarrierIntegral 1 (1 / 2) barrierV (-1) 1 :=
  bounce_action_eq_twice_wkb 1 (1 / 2) (-1) 1 barrierV (fun x => -x) (fun τ => -cos τ)
    sin cos 0 π (2 * π) one_pos pi_pos.le (by linarith [pi_pos]) barrierV_hasDerivAt
    (fun τ _ => ((hasDerivAt_cos τ).neg).congr_deriv (neg_neg _))
    (fun τ _ => hasDerivAt_sin τ)
    (fun τ _ => by simp)
    (by simp) (by simp) (by norm_num [barrierV])
    (by simp) (by simp)
    (fun τ hτ => sin_nonneg_of_nonneg_of_le_pi hτ.1 hτ.2)
    (fun τ hτ => by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hτ.2]) (by linarith [hτ.1]))

/-- Known answer: the WKB barrier integral of the inverted parabola is `π/2`. -/
theorem parabola_wkb : wkbBarrierIntegral 1 (1 / 2) barrierV (-1) 1 = π / 2 := by
  unfold wkbBarrierIntegral barrierV
  rw [← integral_sqrt_one_sub_sq]
  congr 1
  funext x
  congr 1
  ring

/-- Known answer computed independently of the theorem: the Euclidean action of the bounce
is `∫_0^{2π} sin² = π`. -/
theorem parabola_action_direct :
    euclideanActionFrom 1 (1 / 2) barrierV (fun τ => -cos τ) 0 (2 * π) = π := by
  have hDeriv : ∀ τ, deriv (fun τ => -cos τ) τ = sin τ := fun τ => by
    simp
  have hIntegrand : (fun τ => 1 / 2 * deriv (fun τ => -cos τ) τ ^ 2 +
      (barrierV (-cos τ) - 1 / 2)) = fun τ => sin τ ^ 2 := by
    funext τ
    rw [hDeriv τ]
    unfold barrierV
    linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq τ
  unfold euclideanActionFrom
  rw [hIntegrand, integral_sin_sq]
  simp

/-- The theorem and the direct computation agree: `2 · π/2 = π`. -/
example : 2 * wkbBarrierIntegral 1 (1 / 2) barrierV (-1) 1 = π := by
  rw [← parabola_bounce_action, parabola_action_direct]

end Coelestis.RateTheory.Test
