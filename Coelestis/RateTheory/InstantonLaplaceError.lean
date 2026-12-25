import Coelestis.RateTheory.InstantonSecondOrderRate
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
  have hd1 : ∀ t, HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := fun t => by
    have h := (hasDerivAt_neg t).exp
    refine h.congr_deriv ?_
    ring
  have hψ : ∀ t, HasDerivAt (fun t => exp (-t) - 1 + t) (1 - exp (-t)) t := fun t => by
    refine (((hd1 t).sub_const 1).add (hasDerivAt_id t)).congr_deriv ?_
    ring
  have hψ' : ∀ t, HasDerivAt (fun t => 1 - exp (-t)) (exp (-t)) t := fun t => by
    refine ((hd1 t).const_sub 1).congr_deriv ?_
    ring
  have hB : ∀ s ∈ uIcc 0 (0 + u), |1 - exp (-s)| ≤ exp |u| * |u| := by
    intro s hs
    rw [zero_add] at hs
    have hsu : |s| ≤ |u| := by simpa using abs_sub_left_of_mem_uIcc hs
    have h := abs_sub_le_of_deriv_le (fun t => 1 - exp (-t)) (fun t => exp (-t)) 0 s (exp |u|)
      hψ' (fun r hr => by
        rw [zero_add] at hr
        have hr' : r ∈ uIcc 0 u := uIcc_subset_uIcc left_mem_uIcc hs hr
        have hru : |r| ≤ |u| := by simpa using abs_sub_left_of_mem_uIcc hr'
        rw [abs_of_pos (exp_pos _)]
        exact exp_le_exp.2 ((neg_le_abs r).trans hru))
    simp only [zero_add, neg_zero, exp_zero, sub_self, sub_zero] at h
    calc |1 - exp (-s)| ≤ exp |u| * |s| := h
      _ ≤ exp |u| * |u| := mul_le_mul_of_nonneg_left hsu (exp_pos _).le
  have h := abs_sub_le_of_deriv_le _ _ 0 u (exp |u| * |u|) hψ hB
  simp only [zero_add, neg_zero, exp_zero, sub_self, add_zero, sub_zero] at h
  calc _ ≤ exp |u| * |u| * |u| := h
    _ = u ^ 2 * exp |u| := by rw [mul_assoc, ← sq, sq_abs]; ring

/-- `e^{−β/ħ} ≤ 2ħ²/β²`. -/
theorem exp_neg_div_le (β ħ : ℝ) (hβ : 0 < β) (hħ : 0 < ħ) :
    exp (-(β / ħ)) ≤ 2 * ħ ^ 2 / β ^ 2 := by
  have hx : 0 ≤ β / ħ := by positivity
  have h1 : (β / ħ) ^ 2 / 2 ≤ exp (β / ħ) := by
    have := Real.quadratic_le_exp_of_nonneg hx
    nlinarith
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h2 : 1 ≤ 2 * ħ ^ 2 / β ^ 2 * ((β / ħ) ^ 2 / 2) := by
    rw [div_pow]; field_simp; rfl
  calc 1 ≤ 2 * ħ ^ 2 / β ^ 2 * ((β / ħ) ^ 2 / 2) := h2
    _ ≤ 2 * ħ ^ 2 / β ^ 2 * exp (β / ħ) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Gaussian moments are integrable. -/
theorem gauss_moment_integrable (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * exp (-b * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  simpa [Real.rpow_natCast] using h

/-- **Scaling of Gaussian moments**: `∫ xⁿ e^{−(b/ħ) x²} = (√ħ)^{n+1} ∫ xⁿ e^{−b x²}`. -/
theorem gauss_moment_scale (b ħ : ℝ) (hħ : 0 < ħ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * exp (-(b / ħ) * x ^ 2) = √ħ ^ (n + 1) * ∫ x : ℝ, x ^ n * exp (-b * x ^ 2) := by
  have hs : 0 < √ħ := Real.sqrt_pos.2 hħ
  have h := Measure.integral_comp_mul_left (fun y : ℝ => y ^ n * exp (-(b / ħ) * y ^ 2)) (√ħ)
  have hpt : ∀ x : ℝ, (√ħ * x) ^ n * exp (-(b / ħ) * (√ħ * x) ^ 2) =
      √ħ ^ n * (x ^ n * exp (-b * x ^ 2)) := by
    intro x
    rw [mul_pow, mul_pow, Real.sq_sqrt hħ.le,
      show -(b / ħ) * (ħ * x ^ 2) = -b * x ^ 2 by field_simp]
    ring
  simp only [hpt] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h
  have hne : √ħ ≠ 0 := hs.ne'
  calc ∫ x : ℝ, x ^ n * exp (-(b / ħ) * x ^ 2)
      = √ħ * ((√ħ)⁻¹ * ∫ x : ℝ, x ^ n * exp (-(b / ħ) * x ^ 2)) := by field_simp
    _ = √ħ * (√ħ ^ n * ∫ x : ℝ, x ^ n * exp (-b * x ^ 2)) := by rw [← h]
    _ = _ := by ring

/-- The odd moment vanishes. -/
theorem gauss_odd_three (b : ℝ) : ∫ x : ℝ, x ^ 3 * exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ 3 * exp (-b * x ^ 2)) volume
  have hpt : ∀ x : ℝ, (-x) ^ 3 * exp (-b * (-x) ^ 2) = -(x ^ 3 * exp (-b * x ^ 2)) := by
    intro x; rw [neg_sq]; ring
  simp only [hpt, integral_neg] at h
  linarith

/-- A mean-value step: `|G'(y)| ≤ B |y|ⁿ` near `0` and `G(0) = 0` give `|G(x)| ≤ B |x|ⁿ⁺¹`. -/
theorem deriv_bound_step (G G' : ℝ → ℝ) (δ₀ B : ℝ) (n : ℕ) (hB0 : 0 ≤ B)
    (hG : ∀ s, HasDerivAt G (G' s) s) (hG0 : G 0 = 0)
    (hB : ∀ y, |y| ≤ δ₀ → |G' y| ≤ B * |y| ^ n) :
    ∀ x, |x| ≤ δ₀ → |G x| ≤ B * |x| ^ (n + 1) := by
  intro x hx
  have h := abs_sub_le_of_deriv_le G G' 0 x (B * |x| ^ n) hG (fun s hs => by
    rw [zero_add] at hs
    have hs' : |s| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hs
    calc |G' s| ≤ B * |s| ^ n := hB s (hs'.trans hx)
      _ ≤ B * |x| ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs' n) hB0)
  rw [zero_add, hG0, sub_zero] at h
  calc |G x| ≤ B * |x| ^ n * |x| := h
    _ = B * |x| ^ (n + 1) := by ring

/-- **Third-order Taylor bound** at `0`: `|F(x) − F(0) − F₁(0) x − F₂(0) x²/2 − F₃(0) x³/6| ≤
K |x|⁴` if `|F₄| ≤ K` on `[−δ₀, δ₀]`. -/
theorem taylor_third_bound (F F1 F2 F3 F4 : ℝ → ℝ) (δ₀ K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, HasDerivAt F (F1 x) x) (hF1 : ∀ x, HasDerivAt F1 (F2 x) x)
    (hF2 : ∀ x, HasDerivAt F2 (F3 x) x) (hF3 : ∀ x, HasDerivAt F3 (F4 x) x)
    (hF4 : ∀ y, |y| ≤ δ₀ → |F4 y| ≤ K) :
    ∀ x, |x| ≤ δ₀ →
      |F x - F 0 - F1 0 * x - F2 0 / 2 * x ^ 2 - F3 0 / 6 * x ^ 3| ≤ K * |x| ^ 4 := by
  have s3 := deriv_bound_step (fun s => F3 s - F3 0) F4 δ₀ K 0 hK
    (fun s => (hF3 s).sub_const _) (by simp) (fun y hy => by simpa using hF4 y hy)
  have s2 := deriv_bound_step (fun s => F2 s - F2 0 - F3 0 * s) (fun s => F3 s - F3 0) δ₀ K 1 hK
    (fun s => by
      refine (((hF2 s).sub_const (F2 0)).sub ((hasDerivAt_id s).const_mul (F3 0))).congr_deriv ?_
      simp)
    (by simp) s3
  have s1 := deriv_bound_step (fun s => F1 s - F1 0 - F2 0 * s - F3 0 / 2 * s ^ 2)
    (fun s => F2 s - F2 0 - F3 0 * s) δ₀ K 2 hK
    (fun s => by
      refine ((((hF1 s).sub_const (F1 0)).sub ((hasDerivAt_id s).const_mul (F2 0))).sub
        ((hasDerivAt_pow 2 s).const_mul (F3 0 / 2))).congr_deriv ?_
      norm_num; ring)
    (by simp) s2
  have s0 := deriv_bound_step (fun s => F s - F 0 - F1 0 * s - F2 0 / 2 * s ^ 2 - F3 0 / 6 * s ^ 3)
    (fun s => F1 s - F1 0 - F2 0 * s - F3 0 / 2 * s ^ 2) δ₀ K 3 hK
    (fun s => by
      refine (((((hF s).sub_const (F 0)).sub ((hasDerivAt_id s).const_mul (F1 0))).sub
        ((hasDerivAt_pow 2 s).const_mul (F2 0 / 2))).sub
        ((hasDerivAt_pow 3 s).const_mul (F3 0 / 6))).congr_deriv ?_
      norm_num; ring)
    (by simp) s1
  exact s0

/-- `|x|³ ≤ 1 + x⁴`. -/
theorem abs_cube_le (x : ℝ) : |x| ^ 3 ≤ 1 + x ^ 4 := by
  have hx4 : x ^ 4 = |x| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rcases le_total |x| 1 with h | h
  · have := pow_le_one₀ (abs_nonneg x) h (n := 3)
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have := pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)
    rw [hx4]; linarith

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
  set G : ℝ := exp (-(a / (2 * ħ)) * x ^ 2) with hG
  set H : ℝ := exp (-(a / 4 / ħ) * x ^ 2) with hH
  set E2 : ℝ := exp (-(a * δ ^ 2 / 4 / ħ)) with hE2
  have hHx : 0 < H := exp_pos _
  have hGx : 0 < G := exp_pos _
  have hGH : G = H * H := by
    rw [hG, hH, ← exp_add]; congr 1; field_simp; ring
  have hH1 : H ≤ 1 := by
    rw [hH]; apply exp_le_one_iff.2
    have : 0 ≤ a / 4 / ħ * x ^ 2 := by positivity
    linarith
  have hGleH : G ≤ H := by rw [hGH]; exact mul_le_of_le_one_right hHx.le hH1
  have t1 : 0 ≤ K / ħ * (x ^ 4 * H) := by positivity
  have t2 : 0 ≤ 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H) := by positivity
  have t3 : 0 ≤ 2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H) := by positivity
  have t4 : 0 ≤ exp (-η * (1 / ħ - 1)) * exp (-F x) := by positivity
  have t5 : 0 ≤ E2 * (1 + |c| / ħ) * H := by positivity
  have t6 : 0 ≤ E2 * (|c| / ħ) * (x ^ 4 * H) := by positivity
  by_cases hx : |x| ≤ δ
  · obtain ⟨u, hu⟩ : ∃ u, u = (F x - a / 2 * x ^ 2) / ħ := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = F x - a / 2 * x ^ 2 - c * x ^ 3 := ⟨_, rfl⟩
    have hrK : |r| ≤ K * x ^ 4 := by rw [hr]; exact hT x hx
    have hub : |u| ≤ a / 4 / ħ * x ^ 2 := by
      rw [hu, abs_div, abs_of_pos hħ, div_le_iff₀ hħ]
      calc |F x - a / 2 * x ^ 2| ≤ a / 4 * x ^ 2 := hInner x hx
        _ = a / 4 / ħ * x ^ 2 * ħ := by field_simp
    have hE1 : exp (-F x / ħ) = G * exp (-u) := by
      rw [hG, hu, ← exp_add]; congr 1; field_simp; ring
    have hId : exp (-F x / ħ) - G + c / ħ * (x ^ 3 * G) =
        G * (exp (-u) - 1 + u) - G * (r / ħ) := by
      rw [hE1, hu, hr]; field_simp; ring
    have hGe : G * exp |u| ≤ H := by
      rw [hG, hH, ← exp_add]; apply exp_le_exp.2
      have : -(a / (2 * ħ)) * x ^ 2 + a / 4 / ħ * x ^ 2 = -(a / 4 / ħ) * x ^ 2 := by
        field_simp; ring
      linarith
    have hu2 : u ^ 2 ≤ 2 * c ^ 2 / ħ ^ 2 * x ^ 6 + 2 * K ^ 2 / ħ ^ 2 * x ^ 8 := by
      have hur : u = (c * x ^ 3 + r) / ħ := by rw [hu, hr]; ring
      have hr2 : r ^ 2 ≤ (K * x ^ 4) ^ 2 := by
        rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hrK 2
      have h1 : (c * x ^ 3 + r) ^ 2 ≤ 2 * (c * x ^ 3) ^ 2 + 2 * r ^ 2 := by
        nlinarith [sq_nonneg (c * x ^ 3 - r)]
      rw [hur, div_pow]
      have hħ2 : 0 < ħ ^ 2 := by positivity
      rw [div_le_iff₀ hħ2]
      have : (2 * c ^ 2 / ħ ^ 2 * x ^ 6 + 2 * K ^ 2 / ħ ^ 2 * x ^ 8) * ħ ^ 2 =
          2 * (c * x ^ 3) ^ 2 + 2 * (K * x ^ 4) ^ 2 := by field_simp <;> ring
      rw [this]; linarith
    have hA : |G * (exp (-u) - 1 + u)| ≤
        2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H) + 2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H) := by
      rw [abs_mul, abs_of_pos hGx]
      calc G * |exp (-u) - 1 + u| ≤ G * (u ^ 2 * exp |u|) :=
            mul_le_mul_of_nonneg_left (exp_taylor_two u) hGx.le
        _ = u ^ 2 * (G * exp |u|) := by ring
        _ ≤ u ^ 2 * H := mul_le_mul_of_nonneg_left hGe (sq_nonneg u)
        _ ≤ (2 * c ^ 2 / ħ ^ 2 * x ^ 6 + 2 * K ^ 2 / ħ ^ 2 * x ^ 8) * H :=
            mul_le_mul_of_nonneg_right hu2 hHx.le
        _ = _ := by ring
    have hB : |G * (r / ħ)| ≤ K / ħ * (x ^ 4 * H) := by
      rw [abs_mul, abs_of_pos hGx, abs_div, abs_of_pos hħ]
      calc G * (|r| / ħ) ≤ H * (K * x ^ 4 / ħ) :=
            mul_le_mul hGleH (div_le_div_of_nonneg_right hrK hħ.le) (by positivity) hHx.le
        _ = _ := by ring
    rw [hId]
    have hT2 := abs_sub (G * (exp (-u) - 1 + u)) (G * (r / ħ))
    linarith
  · push_neg at hx
    have hFη := hηF x hx.le
    have hħinv : 1 ≤ 1 / ħ := by rw [le_div_iff₀ hħ]; linarith
    have he : exp (-F x / ħ) ≤ exp (-η * (1 / ħ - 1)) * exp (-F x) := by
      rw [← exp_add]; apply exp_le_exp.2
      rw [div_eq_mul_one_div]
      nlinarith [mul_nonneg (sub_nonneg.2 hFη) (sub_nonneg.2 hħinv)]
    have hx2 : δ ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ hδ.le hx.le 2
    have hGb : G ≤ E2 * H := by
      rw [hG, hH, hE2, ← exp_add]; apply exp_le_exp.2
      have : -(a / (2 * ħ)) * x ^ 2 - (-(a * δ ^ 2 / 4 / ħ) + -(a / 4 / ħ) * x ^ 2) =
          a * (δ ^ 2 - x ^ 2) / (4 * ħ) := by field_simp; ring
      have h0 : a * (δ ^ 2 - x ^ 2) / (4 * ħ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
          (by positivity)
      linarith
    have hc3 : |c / ħ * (x ^ 3 * G)| ≤ E2 * (|c| / ħ) * H + E2 * (|c| / ħ) * (x ^ 4 * H) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hħ, abs_pow, abs_of_pos hGx]
      have h1 := abs_cube_le x
      have hcħ : 0 ≤ |c| / ħ := by positivity
      calc |c| / ħ * (|x| ^ 3 * G) ≤ |c| / ħ * ((1 + x ^ 4) * (E2 * H)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 hGb hGx.le (by positivity)) hcħ
        _ = _ := by ring
    have hEpos := exp_pos (-F x / ħ)
    have hT3 : |exp (-F x / ħ) - G + c / ħ * (x ^ 3 * G)| ≤
        |exp (-F x / ħ)| + |G| + |c / ħ * (x ^ 3 * G)| := by
      refine (abs_add_le _ _).trans ?_
      have := abs_sub (exp (-F x / ħ)) G
      linarith
    rw [abs_of_pos hEpos, abs_of_pos hGx] at hT3
    have h5 : E2 * (1 + |c| / ħ) * H = E2 * H + E2 * (|c| / ħ) * H := by ring
    linarith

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
  set s : ℝ := √ħ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hħ
  have hħs : ħ = s ^ 2 := (Real.sq_sqrt hħ.le).symm
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.2 hħ1
  have hħle : ħ ≤ s := by rw [hħs]; nlinarith
  have hħ2 : ħ ^ 2 ≤ ħ * s := by nlinarith
  have hs0' : s ≠ 0 := hs0.ne'
  have T1 : K / ħ * (s ^ 5 * μ4) = K * μ4 * (ħ * s) := by rw [hħs]; field_simp
  have T2 : 2 * c ^ 2 / ħ ^ 2 * (s ^ 7 * μ6) = 2 * c ^ 2 * μ6 * (ħ * s) := by
    rw [hħs]; field_simp
  have T3 : 2 * K ^ 2 / ħ ^ 2 * (s ^ 9 * μ8) ≤ 2 * K ^ 2 * μ8 * (ħ * s) := by
    have : 2 * K ^ 2 / ħ ^ 2 * (s ^ 9 * μ8) = 2 * K ^ 2 * μ8 * (ħ * s) * ħ := by
      rw [hħs]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hħ1
  have T4 : exp (-η * (1 / ħ - 1)) * IF ≤ 2 * exp η / η ^ 2 * IF * (ħ * s) := by
    have he : exp (-η * (1 / ħ - 1)) = exp η * exp (-(η / ħ)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    have hb' := exp_neg_div_le η ħ hη hħ
    rw [he]
    calc exp η * exp (-(η / ħ)) * IF ≤ exp η * (2 * ħ ^ 2 / η ^ 2) * IF :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (exp_pos _).le) hIF
      _ = 2 * exp η / η ^ 2 * IF * ħ ^ 2 := by ring
      _ ≤ 2 * exp η / η ^ 2 * IF * (ħ * s) := mul_le_mul_of_nonneg_left hħ2 (by positivity)
  have T5 : exp (-(β / ħ)) * (1 + |c| / ħ) * (s * μ0) ≤ 2 / β ^ 2 * (1 + |c|) * μ0 * (ħ * s) := by
    have hb' := exp_neg_div_le β ħ hβ hħ
    calc exp (-(β / ħ)) * (1 + |c| / ħ) * (s * μ0) ≤
          2 * ħ ^ 2 / β ^ 2 * (1 + |c| / ħ) * (s * μ0) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = 2 / β ^ 2 * (ħ + |c|) * μ0 * (ħ * s) := by field_simp
      _ ≤ 2 / β ^ 2 * (1 + |c|) * μ0 * (ħ * s) := by gcongr
  have T6 : exp (-(β / ħ)) * (|c| / ħ) * (s ^ 5 * μ4) ≤ |c| * μ4 * (ħ * s) := by
    have h1 : exp (-(β / ħ)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ β / ħ := by positivity
      linarith)
    have : exp (-(β / ħ)) * (|c| / ħ) * (s ^ 5 * μ4) =
        exp (-(β / ħ)) * (|c| * μ4 * (ħ * s)) := by rw [hħs]; field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) h1
  nlinarith [T1, T2, T3, T4, T5, T6]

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
  obtain ⟨a, ha_def⟩ : ∃ a, a = F2 0 := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, c = F3 0 / 6 := ⟨_, rfl⟩
  rw [← ha_def]
  rw [← ha_def] at ha
  have hT : ∀ x, |x| ≤ δ₀ → |F x - a / 2 * x ^ 2 - c * x ^ 3| ≤ K * x ^ 4 := by
    intro x hx
    have h := taylor_third_bound F F1 F2 F3 F4 δ₀ K hK hF hF1 hF2 hF3 hF4 x hx
    rw [hF0, hF10, show |x| ^ 4 = x ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)] at h
    rw [ha_def, hc_def]
    convert h using 2
    ring
  set δ : ℝ := min δ₀ (min 1 (min (a / (8 * (|c| + 1))) (a / (8 * (K + 1))))) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ a / (8 * (|c| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ ≤ a / (8 * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcδ : |c| * δ ≤ a / 8 := by
    rw [le_div_iff₀ (by positivity)] at hδc; nlinarith [abs_nonneg c]
  have hKδ : K * δ ≤ a / 8 := by
    rw [le_div_iff₀ (by positivity)] at hδK; nlinarith
  have hInner : ∀ x, |x| ≤ δ → |F x - a / 2 * x ^ 2| ≤ a / 4 * x ^ 2 := by
    intro x hx
    have hr := hT x (hx.trans hδδ₀)
    have hx0 := abs_nonneg x
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h3 : |c * x ^ 3| ≤ |c| * δ * x ^ 2 := by
      rw [abs_mul, abs_pow, show |x| ^ 3 = |x| * x ^ 2 by rw [hx2]; ring]
      have := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      have hc0 := abs_nonneg c
      calc |c| * (|x| * x ^ 2) ≤ |c| * (δ * x ^ 2) := mul_le_mul_of_nonneg_left this hc0
        _ = _ := by ring
    have hxx : x ^ 2 ≤ δ := by rw [hx2]; nlinarith
    have h4 : K * x ^ 4 ≤ K * δ * x ^ 2 := by
      have : x ^ 4 ≤ δ * x ^ 2 := by
        have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hxx (sq_nonneg x)
      calc K * x ^ 4 ≤ K * (δ * x ^ 2) := mul_le_mul_of_nonneg_left this hK
        _ = _ := by ring
    have hsum : K * δ * x ^ 2 + |c| * δ * x ^ 2 ≤ a / 4 * x ^ 2 := by
      have : K * δ * x ^ 2 + |c| * δ * x ^ 2 = (K * δ + |c| * δ) * x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    calc |F x - a / 2 * x ^ 2| = |(F x - a / 2 * x ^ 2 - c * x ^ 3) + c * x ^ 3| := by
          congr 1; ring
      _ ≤ |F x - a / 2 * x ^ 2 - c * x ^ 3| + |c * x ^ 3| := abs_add_le _ _
      _ ≤ K * x ^ 4 + |c| * δ * x ^ 2 := add_le_add hr h3
      _ ≤ a / 4 * x ^ 2 := by linarith
  have hFlow : ∀ x, |x| ≤ δ → a / 4 * x ^ 2 ≤ F x := fun x hx => by
    have := (abs_le.1 (hInner x hx)).1; linarith
  obtain ⟨η, hη, hηF⟩ := hSep δ hδpos
  have hβpos : 0 < a * δ ^ 2 / 4 := by positivity
  have hbpos : 0 < a / 4 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℝ, μ = fun n => ∫ x : ℝ, x ^ n * exp (-(a / 4) * x ^ 2) := ⟨_, rfl⟩
  have hμ0 : ∀ n, Even n → 0 ≤ μ n := fun n hn => by
    rw [hμ]; exact integral_nonneg fun x => mul_nonneg (hn.pow_nonneg x) (exp_pos _).le
  obtain ⟨IF, hIF⟩ : ∃ IF : ℝ, IF = ∫ x, exp (-F x) := ⟨_, rfl⟩
  have hIF0 : 0 ≤ IF := by rw [hIF]; exact integral_nonneg fun x => (exp_pos _).le
  refine ⟨K * μ 4 + 2 * c ^ 2 * μ 6 + 2 * K ^ 2 * μ 8 + 2 * exp η / η ^ 2 * IF +
    2 / (a * δ ^ 2 / 4) ^ 2 * (1 + |c|) * μ 0 + |c| * μ 4, fun ħ hħ hħ1 => ?_⟩
  have hbħ : 0 < a / 4 / ħ := by positivity
  have hMi : ∀ n : ℕ, Integrable fun x : ℝ => x ^ n * exp (-(a / 4 / ħ) * x ^ 2) :=
    fun n => gauss_moment_integrable (a / 4 / ħ) hbħ n
  have hHi : Integrable fun x : ℝ => exp (-(a / 4 / ħ) * x ^ 2) :=
    integrable_exp_neg_mul_sq hbħ
  have hGi : Integrable fun x : ℝ => exp (-(a / (2 * ħ)) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hG3i : Integrable fun x : ℝ => x ^ 3 * exp (-(a / (2 * ħ)) * x ^ 2) :=
    gauss_moment_integrable (a / (2 * ħ)) (by positivity) 3
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hgi : Integrable fun x => exp (-F x / ħ) := by
    refine Integrable.mono' (hInt.add hHi) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
    by_cases hx : |x| ≤ δ
    · have h1 := hFlow x hx
      have h2 : exp (-F x / ħ) ≤ exp (-(a / 4 / ħ) * x ^ 2) := by
        apply exp_le_exp.2
        have h3 : a / 4 * x ^ 2 / ħ ≤ F x / ħ := div_le_div_of_nonneg_right h1 hħ.le
        have h4 : a / 4 / ħ * x ^ 2 = a / 4 * x ^ 2 / ħ := by ring
        rw [neg_div, neg_mul, h4]; linarith
      linarith [exp_pos (-F x)]
    · push_neg at hx
      have hFη := hηF x hx.le
      have h2 : exp (-F x / ħ) ≤ exp (-F x) := by
        apply exp_le_exp.2
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hħ]; nlinarith
      linarith [exp_pos (-(a / 4 / ħ) * x ^ 2)]
  -- The difference as one integral.
  have hDi : Integrable fun x => exp (-F x / ħ) - exp (-(a / (2 * ħ)) * x ^ 2) := hgi.sub hGi
  have hCi : Integrable fun x => c / ħ * (x ^ 3 * exp (-(a / (2 * ħ)) * x ^ 2)) :=
    hG3i.const_mul _
  have hEq : (∫ x, exp (-F x / ħ)) - √(2 * π * ħ / a) =
      ∫ x, (exp (-F x / ħ) - exp (-(a / (2 * ħ)) * x ^ 2) +
        c / ħ * (x ^ 3 * exp (-(a / (2 * ħ)) * x ^ 2))) := by
    rw [integral_add hDi hCi, integral_sub hgi hGi, integral_const_mul, gauss_odd_three,
      integral_gaussian]
    have : π / (a / (2 * ħ)) = 2 * π * ħ / a := by field_simp
    rw [this]; ring
  rw [hEq]
  set H : ℝ → ℝ := fun x => exp (-(a / 4 / ħ) * x ^ 2) with hHdef
  have i1 : Integrable fun x => K / ħ * (x ^ 4 * H x) := (hMi 4).const_mul (K / ħ)
  have i2 : Integrable fun x => 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) :=
    (hMi 6).const_mul (2 * c ^ 2 / ħ ^ 2)
  have i3 : Integrable fun x => 2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H x) :=
    (hMi 8).const_mul (2 * K ^ 2 / ħ ^ 2)
  have i4 : Integrable fun x => exp (-η * (1 / ħ - 1)) * exp (-F x) :=
    hInt.const_mul (exp (-η * (1 / ħ - 1)))
  have i5 : Integrable fun x => exp (-(a * δ ^ 2 / 4 / ħ)) * (1 + |c| / ħ) * H x :=
    hHi.const_mul (exp (-(a * δ ^ 2 / 4 / ħ)) * (1 + |c| / ħ))
  have i6 : Integrable fun x => exp (-(a * δ ^ 2 / 4 / ħ)) * (|c| / ħ) * (x ^ 4 * H x) :=
    (hMi 4).const_mul (exp (-(a * δ ^ 2 / 4 / ħ)) * (|c| / ħ))
  have i12 : Integrable fun x => K / ħ * (x ^ 4 * H x) + 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) :=
    i1.add i2
  have i123 : Integrable fun x => K / ħ * (x ^ 4 * H x) + 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) +
      2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H x) := i12.add i3
  have i1234 : Integrable fun x => K / ħ * (x ^ 4 * H x) + 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) +
      2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H x) + exp (-η * (1 / ħ - 1)) * exp (-F x) := i123.add i4
  have i12345 : Integrable fun x => K / ħ * (x ^ 4 * H x) + 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) +
      2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H x) + exp (-η * (1 / ħ - 1)) * exp (-F x) +
      exp (-(a * δ ^ 2 / 4 / ħ)) * (1 + |c| / ħ) * H x := i1234.add i5
  have hPi : Integrable fun x => K / ħ * (x ^ 4 * H x) + 2 * c ^ 2 / ħ ^ 2 * (x ^ 6 * H x) +
      2 * K ^ 2 / ħ ^ 2 * (x ^ 8 * H x) + exp (-η * (1 / ħ - 1)) * exp (-F x) +
      exp (-(a * δ ^ 2 / 4 / ħ)) * (1 + |c| / ħ) * H x +
      exp (-(a * δ ^ 2 / 4 / ħ)) * (|c| / ħ) * (x ^ 4 * H x) := i12345.add i6
  have hle := norm_integral_le_of_norm_le hPi (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact laplace_pointwise F a c K δ η ħ hħ hħ1 ha hK hδpos (fun y hy => hT y (hy.trans hδδ₀))
      hInner hηF x)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have hM : ∀ n : ℕ, ∫ x, x ^ n * H x = √ħ ^ (n + 1) * μ n := by
    intro n; rw [hμ]; exact gauss_moment_scale (a / 4) ħ hħ n
  have hM0 : ∫ x, H x = √ħ * μ 0 := by
    have := hM 0; simpa using this
  rw [integral_add i12345 i6, integral_add i1234 i5, integral_add i123 i4,
    integral_add i12 i3, integral_add i1 i2]
  simp only [integral_const_mul, hM, hM0, ← hIF]
  exact laplace_numeric K c η (a * δ ^ 2 / 4) (μ 0) (μ 4) (μ 6) (μ 8) IF ħ hħ hħ1 hK hη hβpos
    (hμ0 0 (by decide)) (hμ0 4 (by decide)) (hμ0 6 (by decide)) (hμ0 8 (by decide)) hIF0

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
  have hT : ∀ (g g' : ℝ → ℝ), (∀ x, HasDerivAt g (g' x) x) →
      ∀ x, HasDerivAt (fun y => g (x₀ + y)) (g' (x₀ + x)) x :=
    fun g g' hg x => (hg (x₀ + x)).comp_const_add x₀ x
  obtain ⟨C, hC⟩ := laplace_error_centered (fun y => f (x₀ + y) - f x₀) (fun y => f1 (x₀ + y))
    (fun y => f2 (x₀ + y)) (fun y => f3 (x₀ + y)) (fun y => f4 (x₀ + y)) δ₀ K hδ₀ hK
    (fun x => (hT f f1 hf x).sub_const (f x₀)) (hT f1 f2 hf1) (hT f2 f3 hf2) (hT f3 f4 hf3)
    (fun y hy => hf4 (x₀ + y) (by simpa using hy)) (by simp) (by simpa using hCrit)
    (by simpa using ha)
    (fun δ hδ => by
      obtain ⟨η, hη, hηf⟩ := hSep δ hδ
      exact ⟨η, hη, fun x hx => by
        have := hηf (x₀ + x) (by simpa using hx)
        show η ≤ f (x₀ + x) - f x₀; linarith⟩)
    (by simpa using hInt.comp_add_left x₀)
  refine ⟨C, fun ħ hħ hħ1 => ?_⟩
  have h := hC ħ hħ hħ1
  have hshift : ∫ x, exp (-(f (x₀ + x) - f x₀) / ħ) = ∫ x, exp (-(f x - f x₀) / ħ) :=
    integral_add_left_eq_self (fun x => exp (-(f x - f x₀) / ħ)) x₀
  simpa only [add_zero, hshift] using h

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
  obtain ⟨C, hC⟩ := laplace_error f f1 f2 f3 f4 x₀ δ₀ K hδ₀ hK hf hf1 hf2 hf3 hf4 hCrit ha
    hSep hInt
  set a := f2 x₀ with ha_def
  have hk : 0 < √(2 * π / a) := Real.sqrt_pos.2 (by positivity)
  refine ⟨C / √(2 * π / a), fun ħ hħ hħ1 => ?_⟩
  have hs : 0 < √ħ := Real.sqrt_pos.2 hħ
  have hg : √(2 * π * ħ / a) = √(2 * π / a) * √ħ := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hgpos : 0 < √(2 * π * ħ / a) := by rw [hg]; positivity
  have h := hC ħ hħ hħ1
  have hrw : (∫ x, exp (-(f x - f x₀) / ħ)) / √(2 * π * ħ / a) - 1 =
      ((∫ x, exp (-(f x - f x₀) / ħ)) - √(2 * π * ħ / a)) / √(2 * π * ħ / a) := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hgpos, div_le_iff₀ hgpos]
  calc _ ≤ C * (ħ * √ħ) := h
    _ = C / √(2 * π / a) * ħ * √(2 * π * ħ / a) := by rw [hg]; field_simp

end Coelestis.RateTheory
