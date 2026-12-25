import CoelestisStatements.RateTheory.InstantonSecondOrderRate
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Laplace asymptotics with an `O(ħ)` relative error (RT-13)

Theory. For an action `f` with a nondegenerate global minimum at `x₀` (`f''(x₀) = a > 0`), the
one-dimensional Laplace integral satisfies
`∫ e^{−(f(x) − f(x₀))/ħ} dx = √(2πħ/a) (1 + O(ħ))` as `ħ → 0⁺`.
The leading term is `laplace_asymptotic` (RT-13); this module gives the explicit error:
`|∫ e^{−(f − f(x₀))/ħ} − √(2πħ/a)| ≤ C ħ^{3/2}` for `0 < ħ ≤ 1`.

Assumptions (explicit hypotheses): `f` four times differentiable (`f₁, …, f₄`), `f₁(x₀) = 0`,
`a = f₂(x₀) > 0`, `|f₄| ≤ K` on `[x₀ − δ₀, x₀ + δ₀]`; separation (for every `δ > 0` there is
`η > 0` with `f ≥ f(x₀) + η` when `|x − x₀| ≥ δ`); `e^{−(f − f(x₀))}` integrable.

Proof sketch.
* `taylor_third_bound`: `|F(x) − a x²/2 − c x³| ≤ K x⁴` near `0` (`F(x) = f(x₀ + x) − f(x₀)`,
  `c = f₃(x₀)/6`), by four applications of the mean-value bound.
* Near the minimum `e^{−F/ħ} = G e^{−u}` with the Gaussian `G = e^{−a x²/(2ħ)}` and
  `u = (c x³ + r)/ħ`; `|e^{−u} − 1 + u| ≤ u² e^{|u|}` (`exp_taylor_two`). The cubic term `c x³ G/ħ`
  is odd and integrates to zero (`gauss_odd_three`); the rest is bounded by Gaussian moments
  `∫ x^{2k} e^{−a x²/(4ħ)} = ħ^{k+1/2} μ_k` (`gauss_moment_scale`), each `O(ħ^{3/2})`.
* Away from the minimum both integrands are `O(e^{−β/ħ}) ≤ O(ħ²)` (`exp_neg_div_le`).
* `laplace_relative_error`: the general statement by translation.

Version: one-dimensional Laplace integral with amplitude `1` (the partition function of the
reactant well). Not covered: the `N`-dimensional error bound and a nonconstant amplitude.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Real

namespace Coelestis.RateTheory

/-- Second-order remainder of the exponential: `|e^{−u} − 1 + u| ≤ u² e^{|u|}`. -/
theorem exp_taylor_two (u : ℝ) : |exp (-u) - 1 + u| ≤ u ^ 2 * exp |u| := by
  sorry

/-- `e^{−β/ħ} ≤ 2ħ²/β²`. -/
theorem exp_neg_div_le (β ħ : ℝ) (hβ : 0 < β) (hħ : 0 < ħ) :
    exp (-(β / ħ)) ≤ 2 * ħ ^ 2 / β ^ 2 := by
  sorry

/-- Gaussian moments are integrable. -/
theorem gauss_moment_integrable (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * exp (-b * x ^ 2) := by
  sorry

/-- **Scaling of Gaussian moments**: `∫ xⁿ e^{−(b/ħ) x²} = (√ħ)^{n+1} ∫ xⁿ e^{−b x²}`. -/
theorem gauss_moment_scale (b ħ : ℝ) (hħ : 0 < ħ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * exp (-(b / ħ) * x ^ 2) = √ħ ^ (n + 1) * ∫ x : ℝ, x ^ n * exp (-b * x ^ 2) := by
  sorry

/-- The odd moment vanishes. -/
theorem gauss_odd_three (b : ℝ) : ∫ x : ℝ, x ^ 3 * exp (-b * x ^ 2) = 0 := by
  sorry

/-- A mean-value step: `|G'(y)| ≤ B |y|ⁿ` near `0` and `G(0) = 0` give `|G(x)| ≤ B |x|ⁿ⁺¹`. -/
theorem deriv_bound_step (G G' : ℝ → ℝ) (δ₀ B : ℝ) (n : ℕ) (hB0 : 0 ≤ B)
    (hG : ∀ s, HasDerivAt G (G' s) s) (hG0 : G 0 = 0)
    (hB : ∀ y, |y| ≤ δ₀ → |G' y| ≤ B * |y| ^ n) :
    ∀ x, |x| ≤ δ₀ → |G x| ≤ B * |x| ^ (n + 1) := by
  sorry

/-- **Third-order Taylor bound** at `0`: `|F(x) − F(0) − F₁(0) x − F₂(0) x²/2 − F₃(0) x³/6| ≤
K |x|⁴` if `|F₄| ≤ K` on `[−δ₀, δ₀]`. -/
theorem taylor_third_bound (F F1 F2 F3 F4 : ℝ → ℝ) (δ₀ K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, HasDerivAt F (F1 x) x) (hF1 : ∀ x, HasDerivAt F1 (F2 x) x)
    (hF2 : ∀ x, HasDerivAt F2 (F3 x) x) (hF3 : ∀ x, HasDerivAt F3 (F4 x) x)
    (hF4 : ∀ y, |y| ≤ δ₀ → |F4 y| ≤ K) :
    ∀ x, |x| ≤ δ₀ →
      |F x - F 0 - F1 0 * x - F2 0 / 2 * x ^ 2 - F3 0 / 6 * x ^ 3| ≤ K * |x| ^ 4 := by
  sorry

/-- `|x|³ ≤ 1 + x⁴`. -/
theorem abs_cube_le (x : ℝ) : |x| ^ 3 ≤ 1 + x ^ 4 := by
  sorry

/-- The pointwise bound behind the Laplace error estimate. -/
theorem laplace_pointwise (F : ℝ → ℝ) (a c K δ η ħ : ℝ) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (ha : 0 < a) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hT : ∀ x, |x| ≤ δ → |F x - a / 2 * x ^ 2 - c * x ^ 3| ≤ K * x ^ 4)
    (hInner : ∀ x, |x| ≤ δ → |F x - a / 2 * x ^ 2| ≤ a / 4 * x ^ 2)
    (hηF : ∀ x, δ ≤ |x| → η ≤ F x) (x : ℝ) :
    |exp (-F x / ħ) - exp (-(a / (2 * ħ)) * x ^ 2) +
        c / ħ * (x ^ 3 * exp (-(a / (2 * ħ)) * x ^ 2))| ≤
      K / ħ * (x ^ 4 * exp (-(a / 4 / ħ) * x ^ 2)) +
        2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * exp (-(a / 4 / ħ) * x ^ 2)) +
        2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * exp (-(a / 4 / ħ) * x ^ 2)) +
        exp (-η * (1 / ħ - 1)) * exp (-F x) +
        exp (-(a * δ ^ 2 / 4 / ħ)) * (1 + |c| / ħ) * exp (-(a / 4 / ħ) * x ^ 2) +
        exp (-(a * δ ^ 2 / 4 / ħ)) * (|c| / ħ) * (x ^ 4 * exp (-(a / 4 / ħ) * x ^ 2)) := by
  sorry

/-- The numerical part of the Laplace error estimate. -/
theorem laplace_numeric (K c η β μ0 μ4 μ6 μ8 IF ħ : ℝ) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (hK : 0 ≤ K) (hη : 0 < η) (hβ : 0 < β) (hμ0 : 0 ≤ μ0) (hμ4 : 0 ≤ μ4) (hμ6 : 0 ≤ μ6)
    (hμ8 : 0 ≤ μ8) (hIF : 0 ≤ IF) :
    K / ħ * (√ħ ^ 5 * μ4) + 2 * c ^ 2 / ħ ^ 2 * (√ħ ^ 7 * μ6) +
        2 * K ^ 2 / ħ ^ 2 * (√ħ ^ 9 * μ8) + exp (-η * (1 / ħ - 1)) * IF +
        exp (-(β / ħ)) * (1 + |c| / ħ) * (√ħ * μ0) +
        exp (-(β / ħ)) * (|c| / ħ) * (√ħ ^ 5 * μ4) ≤
      (K * μ4 + 2 * c ^ 2 * μ6 + 2 * K ^ 2 * μ8 + 2 * exp η / η ^ 2 * IF +
        2 / β ^ 2 * (1 + |c|) * μ0 + |c| * μ4) * (ħ * √ħ) := by
  sorry

/-- **Laplace method with error bound (centred form).** For `F(0) = 0`, `F'(0) = 0`,
`a = F''(0) > 0`, `|F⁗| ≤ K` near `0`, separation and integrability,
`|∫ e^{−F/ħ} − √(2πħ/a)| ≤ C ħ^{3/2}` for `0 < ħ ≤ 1`. -/
theorem laplace_error_centered (F F1 F2 F3 F4 : ℝ → ℝ) (δ₀ K : ℝ) (hδ₀ : 0 < δ₀) (hK : 0 ≤ K)
    (hF : ∀ x, HasDerivAt F (F1 x) x) (hF1 : ∀ x, HasDerivAt F1 (F2 x) x)
    (hF2 : ∀ x, HasDerivAt F2 (F3 x) x) (hF3 : ∀ x, HasDerivAt F3 (F4 x) x)
    (hF4 : ∀ y, |y| ≤ δ₀ → |F4 y| ≤ K) (hF0 : F 0 = 0) (hF10 : F1 0 = 0) (ha : 0 < F2 0)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x| → η ≤ F x)
    (hInt : Integrable fun x => exp (-F x)) :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-F x / ħ)) - √(2 * π * ħ / F2 0)| ≤ C * (ħ * √ħ) := by
  sorry

/-- **Laplace method with error bound.** For an action `f` with `f′(x₀) = 0`, `a = f″(x₀) > 0`,
`|f⁗| ≤ K` on `[x₀ − δ₀, x₀ + δ₀]`, separation of the minimum and integrability,
`|∫ e^{−(f − f(x₀))/ħ} − √(2πħ/a)| ≤ C ħ^{3/2}` for `0 < ħ ≤ 1`. -/
theorem laplace_error (f f1 f2 f3 f4 : ℝ → ℝ) (x₀ δ₀ K : ℝ) (hδ₀ : 0 < δ₀) (hK : 0 ≤ K)
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, HasDerivAt f2 (f3 x) x) (hf3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ y, |y - x₀| ≤ δ₀ → |f4 y| ≤ K) (hCrit : f1 x₀ = 0) (ha : 0 < f2 x₀)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable fun x => exp (-(f x - f x₀))) :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-(f x - f x₀) / ħ)) - √(2 * π * ħ / f2 x₀)| ≤ C * (ħ * √ħ) := by
  sorry

/-- **Laplace method, relative `O(ħ)` error.** Under the hypotheses of `laplace_error`,
`|(∫ e^{−(f − f(x₀))/ħ}) / √(2πħ/a) − 1| ≤ C ħ` for `0 < ħ ≤ 1`. -/
theorem laplace_relative_error (f f1 f2 f3 f4 : ℝ → ℝ) (x₀ δ₀ K : ℝ) (hδ₀ : 0 < δ₀)
    (hK : 0 ≤ K)
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, HasDerivAt f2 (f3 x) x) (hf3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ y, |y - x₀| ≤ δ₀ → |f4 y| ≤ K) (hCrit : f1 x₀ = 0) (ha : 0 < f2 x₀)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable fun x => exp (-(f x - f x₀))) :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-(f x - f x₀) / ħ)) / √(2 * π * ħ / f2 x₀) - 1| ≤ C * ħ := by
  sorry

end Coelestis.RateTheory
