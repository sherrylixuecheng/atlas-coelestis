import Coelestis.RateTheory.InstantonLaplaceError

/-!
# Tests for the Laplace method with an `O(ħ)` relative error (RT-13)

* Known answer: for the harmonic action `f(x) = x²/2` (`a = 1`) the Laplace integral is exactly
  the leading term, `∫ e^{−f/ħ} = √(2πħ/1)`.
* Non-vacuity: every hypothesis of `laplace_relative_error` holds for `f(x) = x²/2` at `x₀ = 0`
  (`f₁ = x`, `f₂ = 1`, `f₃ = f₄ = 0`, `K = 0`).
-/

set_option autoImplicit false

open MeasureTheory Real

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- Known answer: the harmonic Laplace integral equals `√(2πħ/a)` exactly. -/
theorem harmonic_laplace_exact (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ x : ℝ, exp (-(x ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) / ħ) = √(2 * π * ħ / 1) := by
  have h : (fun x : ℝ => exp (-(x ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) / ħ)) =
      fun x : ℝ => exp (-(1 / (2 * ħ)) * x ^ 2) := by
    funext x; congr 1; field_simp; ring
  rw [h, integral_gaussian]
  congr 1; field_simp

/-- Non-vacuity: the relative `O(ħ)` error bound for the harmonic action. -/
theorem harmonic_relative_error :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-((fun x : ℝ => x ^ 2 / 2) x - (fun x : ℝ => x ^ 2 / 2) 0) / ħ)) /
          √(2 * π * ħ / (fun _ : ℝ => (1 : ℝ)) 0) - 1| ≤ C * ħ := by
  refine laplace_relative_error (fun x => x ^ 2 / 2) (fun x => x) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) 0 1 0 one_pos le_rfl
    (fun x => ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num))
    (fun x => hasDerivAt_id' x) (fun x => hasDerivAt_const x _) (fun x => hasDerivAt_const x _)
    (fun _ _ => by simp) rfl one_pos ?_ ?_
  · intro δ hδ
    refine ⟨δ ^ 2 / 2, by positivity, fun x hx => ?_⟩
    rw [sub_zero] at hx
    have h2 : δ ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ hδ.le hx 2
    linarith
  · have h : (fun x : ℝ => exp (-((fun x : ℝ => x ^ 2 / 2) x - (fun x : ℝ => x ^ 2 / 2) 0))) =
        fun x : ℝ => exp (-(1 / 2) * x ^ 2) := by
      funext x; congr 1; simp only; ring
    rw [h]
    exact integrable_exp_neg_mul_sq (by norm_num)

end CoelestisTest.RateTheory
