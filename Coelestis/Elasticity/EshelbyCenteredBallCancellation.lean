import Coelestis.Elasticity.KelvinOffPoleNavier
import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# EA-14 · Centered-ball cancellation for odd Kelvin derivatives

Reflection makes the volume integral of an odd kernel over a centered
ball vanish and preserves the evenness of an even-kernel ball potential.
Cartesian differentiation flips parity, so the first and third partials
of such a potential vanish at the center. These are the local
cancellations in the volume derivative argument for the ellipsoidal
inclusion of Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric Set

namespace Coelestis.Elasticity

private theorem neg_preimage_centered_ball (r : ℝ) :
    (fun y : Position => -y) ⁻¹' ball 0 r = ball 0 r := by
  ext y
  simp only [mem_preimage, mem_ball, dist_zero_right, norm_neg]

/-- Reflection cancels an odd kernel integrated over a centered ball. -/
theorem eshelby_centered_ball_integral_odd (r : ℝ) (f : Position → ℝ) (hf : Function.Odd f) :
    (∫ y in ball (0 : Position) r, f y) = 0 := by
  have hM := (volume : Measure Position).measurePreserving_neg
  have hEq := hM.setIntegral_preimage_emb (Homeomorph.neg Position).measurableEmbedding
    f (ball (0 : Position) r)
  rw [neg_preimage_centered_ball r] at hEq
  have hNeg : (∫ y in ball (0 : Position) r, f (-y)) = -(∫ y in ball (0 : Position) r, f y) := by
    rw [show (fun y : Position => f (-y)) = (fun y => -f y) from funext hf, integral_neg]
  linarith only [hEq, hNeg]

/-- The volume potential of a centered ball is even for an even kernel. -/
theorem eshelby_centered_ball_potential_even (r : ℝ) (f : Position → ℝ) (hf : Function.Even f) :
    Function.Even (fun x : Position => ∫ y in ball (0 : Position) r, f (x - y)) := by
  intro x
  have hM := (volume : Measure Position).measurePreserving_neg
  have hEq := hM.setIntegral_preimage_emb (Homeomorph.neg Position).measurableEmbedding
    (fun y : Position => f (x - y)) (ball (0 : Position) r)
  rw [neg_preimage_centered_ball r] at hEq
  calc
    (∫ y in ball (0 : Position) r, f (-x - y)) =
        ∫ y in ball (0 : Position) r, f (x - -y) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change f (-x - y) = f (x - -y)
      rw [show -x - y = -(x - -y) by abel, hf]
    _ = _ := hEq

private theorem eshelby_kelvin_partial_reflect (f : (Fin 3 → ℝ) → ℝ) (s : ℝ)
    (hf : ∀ x, f (-x) = s * f x) (x : Fin 3 → ℝ) (i : Fin 3) :
    kelvinPartial f i (-x) = -s * kelvinPartial f i x := by
  have hReflect (t : ℝ) : kelvinTranslate (-x) i t = -kelvinTranslate x i (-t) := by
    funext j
    by_cases hj : j = i <;> simp [kelvinTranslate, hj] <;> ring
  let g (u : ℝ) := f (kelvinTranslate x i u)
  have hEq : (fun t : ℝ => f (kelvinTranslate (-x) i t)) = (fun t : ℝ => s * g (-t)) := by
    funext t
    rw [hReflect, hf]
  change deriv (fun t => f (kelvinTranslate (-x) i t)) 0 = -s * deriv g 0
  rw [hEq, deriv_const_mul_field, deriv_comp_neg g, neg_zero, mul_neg, neg_mul]

/-- The first and third coordinate derivatives of an even potential vanish at the center. -/
theorem eshelby_even_potential_odd_partials_center (f : (Fin 3 → ℝ) → ℝ) (hf : Function.Even f)
    (i j k : Fin 3) :
    kelvinPartial f i 0 = 0 ∧
      kelvinPartial (kelvinPartial (kelvinPartial f i) j) k 0 = 0 := by
  have h1 (x : Fin 3 → ℝ) : kelvinPartial f i (-x) = (-1 : ℝ) * kelvinPartial f i x :=
    eshelby_kelvin_partial_reflect f 1 (fun x => by rw [hf x, one_mul]) x i
  have h2 (x : Fin 3 → ℝ) : kelvinPartial (kelvinPartial f i) j (-x) =
      1 * kelvinPartial (kelvinPartial f i) j x := by
    simpa only [neg_neg] using eshelby_kelvin_partial_reflect (kelvinPartial f i) (-1) h1 x j
  have h3 := eshelby_kelvin_partial_reflect (kelvinPartial (kelvinPartial f i) j) 1 h2 0 k
  have h1₀ := h1 0
  simp only [neg_zero, neg_mul, one_mul] at h1₀ h3
  exact ⟨by linarith only [h1₀], by linarith only [h3]⟩

end Coelestis.Elasticity
