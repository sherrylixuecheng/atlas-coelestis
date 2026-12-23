import Coelestis.CriticalPhenomena.WidomScaling

/-!
# Tests for CP-10 · Widom scaling hypothesis

1. **Known answer, 2D Ising**: `a_t = 1/2`, `a_h = 15/16` give the exact Onsager–Yang exponents
   `α = 0`, `β = 1/8`, `γ = 7/4`, `δ = 15`.
2. **Known answer, mean field**: `a_t = 1/2`, `a_h = 3/4` give `α = 0`, `β = 1/2`, `γ = 1`,
   `δ = 3`, and the Rushbrooke, Widom and Griffiths equalities hold for them.
3. **The hypotheses can hold together**: `f(t, h) = t² + t h²` is homogeneous with `a_t = 1/2`,
   `a_h = 1/4`, and `0 < a_t`, `0 < a_h < 1`.
4. **Known answer**: for that `f`, `χ(t, 0) = −∂²f/∂h² (t, 0) = −2t`, consistent with the derived
   power law `χ(t, 0) = t^{−γ} χ(1, 0)` and `γ = (2 a_h − 1)/a_t = −1`.
-/

namespace Coelestis.CriticalPhenomena.Test

open Coelestis.CriticalPhenomena

/-- Test 1: two-dimensional Ising exponents. -/
example : widomAlpha (1 / 2) = 0 ∧ widomBeta (1 / 2) (15 / 16) = 1 / 8 ∧
    widomGamma (1 / 2) (15 / 16) = 7 / 4 ∧ widomDelta (15 / 16) = 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [widomAlpha, widomBeta, widomGamma, widomDelta]

/-- Test 2: mean-field exponents. -/
example : widomAlpha (1 / 2) = 0 ∧ widomBeta (1 / 2) (3 / 4) = 1 / 2 ∧
    widomGamma (1 / 2) (3 / 4) = 1 ∧ widomDelta (3 / 4) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [widomAlpha, widomBeta, widomGamma, widomDelta]

/-- Test 2: the scaling equalities at the mean-field values. -/
example : widomAlpha (1 / 2) + 2 * widomBeta (1 / 2) (3 / 4) + widomGamma (1 / 2) (3 / 4) = 2 ∧
    widomGamma (1 / 2) (3 / 4) = widomBeta (1 / 2) (3 / 4) * (widomDelta (3 / 4) - 1) ∧
    widomAlpha (1 / 2) + widomBeta (1 / 2) (3 / 4) * (1 + widomDelta (3 / 4)) = 2 :=
  ⟨widom_rushbrooke (by norm_num), widom_gamma_eq (by norm_num) (by norm_num),
    widom_griffiths (by norm_num) (by norm_num)⟩

/-- A homogeneous free energy with `a_t = 1/2`, `a_h = 1/4`. -/
private def fTest (t h : ℝ) : ℝ := t ^ 2 + t * h ^ 2

private theorem fTest_hom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ,
    fTest (l ^ (1 / 2 : ℝ) * t) (l ^ (1 / 4 : ℝ) * h) = l * fTest t h := by
  intro l hl t h
  have h2 : (l ^ (1 / 2 : ℝ)) ^ 2 = l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
  have h4 : (l ^ (1 / 4 : ℝ)) ^ 2 = l ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
  simp only [fTest, mul_pow, h2, h4]
  have h22 : l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ) = l := by rw [← sq, h2]
  linear_combination t * h ^ 2 * h22

/-- Test 3: the hypotheses of the derived power laws hold together. -/
example : (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
    ∀ l : ℝ, 0 < l → ∀ t h : ℝ,
      fTest (l ^ (1 / 2 : ℝ) * t) (l ^ (1 / 4 : ℝ) * h) = l * fTest t h :=
  ⟨by norm_num, by norm_num, by norm_num, fTest_hom⟩

/-- Test 4: the susceptibility of `fTest` is `−2t`. -/
private theorem fTest_susceptibility (t : ℝ) : scalingSusceptibility fTest t 0 = -2 * t := by
  have hd : deriv (fTest t) = fun h => 2 * t * h := by
    funext h
    have hsq : HasDerivAt (fun x : ℝ => x * x) (1 * h + h * 1) h :=
      (hasDerivAt_id h).mul (hasDerivAt_id h)
    have : HasDerivAt (fTest t) (t * (1 * h + h * 1)) h := by
      have hfun : fTest t = fun x => t ^ 2 + t * (x * x) := by
        funext x; simp only [fTest, sq]
      rw [hfun]
      exact (hsq.const_mul t).const_add (t ^ 2)
    rw [this.deriv]; ring
  have hd2 : deriv (fun h : ℝ => 2 * t * h) 0 = 2 * t := by
    simp
  simp only [scalingSusceptibility, hd, hd2]
  ring

/-- Test 4: the derived power law agrees with the direct computation (`γ = −1`). -/
example : widomGamma (1 / 2) (1 / 4) = -1 ∧ ∀ t, 0 < t →
    scalingSusceptibility fTest t 0 =
      t ^ (-widomGamma (1 / 2) (1 / 4)) * scalingSusceptibility fTest 1 0 :=
  ⟨by norm_num [widomGamma],
    (widom_susceptibility_power_law (by norm_num) fTest_hom).1⟩

end Coelestis.CriticalPhenomena.Test
