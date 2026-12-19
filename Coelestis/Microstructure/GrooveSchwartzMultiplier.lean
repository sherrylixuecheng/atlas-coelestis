import Mathlib

/-!
# MK-22 · Schwartz multiplier of the one-dimensional biharmonic heat kernel

In the 2π Fourier convention the multiplier at unit time is
exp(-(2π)^4 ξ^4). Its derivatives are polynomial multiples of the same
function. Differentiation acts on the polynomial factor through a
first-order polynomial operator. The exponential series bounds the
monomials, and their finite coefficient sum bounds each Schwartz seminorm.
-/

set_option autoImplicit false
open Polynomial Real
open scoped SchwartzMap ContDiff
namespace Coelestis.Microstructure

noncomputable def grooveWeight (a x : ℝ) : ℝ := Real.exp (-(a * x ^ 4))

theorem groove_weight_deriv (a x : ℝ) :
    HasDerivAt (grooveWeight a) (-4 * a * x ^ 3 * grooveWeight a x) x := by
  let exponent : ℝ[X] := monomial 4 (-a)
  have h := (exponent.hasDerivAt x).exp
  convert h using 1
  · funext y
    simp [grooveWeight, exponent, eval_monomial]
  · simp only [exponent, derivative_monomial, grooveWeight, eval_monomial, neg_mul]
    norm_num
    ring

theorem groove_weight_polynomial (a : ℝ) (n : ℕ) :
    ∃ p : ℝ[X], ∀ x, iteratedDeriv n (grooveWeight a) x = p.eval x * grooveWeight a x := by
  have hIterated (j : ℕ) (q : ℝ[X]) :
      ∃ p : ℝ[X], ∀ x, iteratedDeriv j (fun y => q.eval y * grooveWeight a y) x =
        p.eval x * grooveWeight a x := by
    induction j generalizing q with
    | zero =>
      exact ⟨q, fun x => by rw [iteratedDeriv_zero]⟩
    | succ j ih =>
      let d := q.derivative + monomial 3 (-4*a) * q
      have hNext : deriv (fun y => q.eval y * grooveWeight a y) =
          fun y => d.eval y * grooveWeight a y := by
        funext y
        have h := (q.hasDerivAt y).mul (groove_weight_deriv a y)
        calc
          _ = _ := h.deriv
          _ = _ := by
            simp only [d, eval_add, eval_mul, eval_monomial]
            ring
      rw [iteratedDeriv_succ', hNext]
      exact ih d
  simpa only [eval_one, one_mul] using hIterated n 1

theorem groove_weight_bound {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (x : ℝ) :
    |x| ^ n * grooveWeight a x ≤ (n.factorial : ℝ) := by
  have hfactorial : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rcases le_total |x| 1 with hx | hx
  · have hweight : grooveWeight a x ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans ha) (by positivity)))
    calc
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg x) hx) hweight (Real.exp_pos _).le zero_le_one
      _ ≤ _ := by simpa only [one_mul] using hfactorial
  have hx4 : |x| ≤ x ^ 4 := by
    have h := pow_le_pow_right₀ hx (show 1 ≤ (4 : ℕ) by decide)
    rwa [pow_one, Even.pow_abs (show Even (4 : ℕ) from ⟨2, rfl⟩)] at h
  have hcompare : grooveWeight a x ≤ Real.exp (-|x|) :=
    Real.exp_le_exp.mpr (neg_le_neg (hx4.trans (le_mul_of_one_le_left (by positivity) ha)))
  have hpos : (0 : ℝ) < n.factorial := zero_lt_one.trans_le hfactorial
  have hexp := (div_le_iff₀ hpos).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n)
  calc
    _ ≤ |x| ^ n * Real.exp (-|x|) := mul_le_mul_of_nonneg_left hcompare (by positivity)
    _ = |x| ^ n / Real.exp |x| := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hexp)

theorem groove_weight_decay {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (p : ℝ[X]) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖p.eval x * grooveWeight a x‖ ≤ C := by
  refine ⟨∑ n ∈ p.support, |p.coeff n| * ((k+n).factorial : ℝ), fun x => ?_⟩
  rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  calc
    _ ≤ ‖x‖ ^ k * ∑ n ∈ p.support, ‖p.coeff n * x ^ n * grooveWeight a x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ n ∈ p.support, ‖x‖ ^ k * ‖p.coeff n * x ^ n * grooveWeight a x‖ :=
      Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      have hw : 0 < grooveWeight a x := Real.exp_pos _
      calc
        _ = |p.coeff n| * (|x| ^ (k+n) * grooveWeight a x) := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (groove_weight_bound ha (k+n) x) (abs_nonneg _)

noncomputable def grooveMultiplier (a : ℝ) (ha : 1 ≤ a) : 𝓢(ℝ, ℝ) where
  toFun := grooveWeight a
  smooth' := by unfold grooveWeight; fun_prop
  decay' := by
    intro k n
    obtain ⟨p,hp⟩ := groove_weight_polynomial a n
    obtain ⟨C,hC⟩ := groove_weight_decay ha k p
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
    exact hC x

end Coelestis.Microstructure
