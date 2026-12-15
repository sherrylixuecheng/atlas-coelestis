import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # ML imaginary-axis zeros paper, §3: the logarithmic form of the zero equation

With `w = -Q tan γ - iQ` and `αL = i r₀` (`r₀ = α/(Γ(ε)x) > 0`), at a point where `|δ| < 1`:
`e^w = αL(1+δ)` iff there is `m ∈ ℤ` with the phase equation `Q = -π/2 - 2πm - Arg(1+δ)` and the
modulus equation `Q tan γ + log r₀ = -log|1+δ|` (i.e. `h = -log|1+δ|`).
On the strip `S_k` the phase equation forces `m = -k` and `k ≥ 1`. -/

open Complex Real

namespace PaperVerify.MLZero

lemma one_add_ne {δ : ℂ} (hδ : ‖δ‖ < 1) : (1 + δ) ≠ 0 := by
  intro h
  have : δ = -1 := by linear_combination h
  rw [this] at hδ; simp at hδ

lemma re_one_add_pos {δ : ℂ} (hδ : ‖δ‖ < 1) : 0 < (1 + δ).re := by
  have := Complex.abs_re_le_norm δ
  rw [Complex.add_re, Complex.one_re]
  have := neg_abs_le δ.re
  linarith

lemma abs_arg_lt {δ : ℂ} (hδ : ‖δ‖ < 1) : |arg (1 + δ)| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_one_add_pos hδ))

/-- the polar form of `i r₀ (1+δ)` -/
lemma polar {δ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hδ : ‖δ‖ < 1) :
    I * r₀ * (1 + δ) = cexp (((Real.log r₀ + Real.log ‖1 + δ‖ : ℝ) : ℂ) +
      ((π / 2 + arg (1 + δ) : ℝ) : ℂ) * I) := by
  have hn : 0 < ‖1 + δ‖ := norm_pos_iff.2 (one_add_ne hδ)
  rw [Complex.exp_add]
  have e1 : cexp ((Real.log r₀ + Real.log ‖1 + δ‖ : ℝ) : ℂ) = r₀ * ‖1 + δ‖ := by
    rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hr₀, Real.exp_log hn]; push_cast; ring
  have e3 : cexp (((π / 2 + arg (1 + δ) : ℝ) : ℂ) * I) = I * cexp (arg (1 + δ) * I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [e1, e3]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (1 + δ)
  conv_lhs => rw [← hpolar]
  ring

/-- **the zero equation in logarithmic form** (eq:A, eq:B) -/
theorem zero_iff {δ : ℂ} {Q t r₀ : ℝ} (hr₀ : 0 < r₀) (hδ : ‖δ‖ < 1) :
    cexp (((-(Q * t)) : ℝ) + ((-Q : ℝ) : ℂ) * I) = I * r₀ * (1 + δ) ↔
      ∃ m : ℤ, Q = -(π / 2) - 2 * π * m - arg (1 + δ) ∧
        Q * t + Real.log r₀ = -Real.log ‖1 + δ‖ := by
  rw [polar hr₀ hδ, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp at hre him
    refine ⟨n, by linarith, by linarith⟩
  · rintro ⟨m, h1, h2⟩
    refine ⟨m, ?_⟩
    apply Complex.ext <;> simp <;> linarith

/-- **phase strips**: on `S_k`, with `|Arg(1+δ)| < π/2`, the phase equation forces `m = -k`,
and `k ≥ 1` when `Q > 0`. -/
theorem strip_index {Q a : ℝ} {k m : ℤ} (hQ0 : 0 < Q)
    (hk1 : 2 * π * k - 3 * π / 2 < Q) (hk2 : Q ≤ 2 * π * k + π / 2) (ha : |a| < π / 2)
    (hph : Q = -(π / 2) - 2 * π * m - a) : m = -k ∧ 1 ≤ k := by
  have hπ := Real.pi_pos
  have ha' := abs_lt.1 ha
  have h1 : (-m : ℝ) < k + 3 / 4 := by
    have : 2 * π * (-m : ℝ) < 2 * π * (k + 3 / 4) := by nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have h2 : (k : ℝ) - 3 / 4 < -m := by
    have : 2 * π * ((k : ℝ) - 3 / 4) < 2 * π * (-m : ℝ) := by nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have h3 : (0 : ℝ) < -m := by
    have : 0 < 2 * π * (-m : ℝ) := by nlinarith
    exact pos_of_mul_pos_right this (by positivity)
  have e : -m = k := by
    have a1 : -m < k + 1 := by exact_mod_cast (by push_cast; linarith : ((-m : ℤ) : ℝ) < k + 1)
    have a2 : k - 1 < -m := by exact_mod_cast (by push_cast; linarith : ((k : ℤ) : ℝ) - 1 < -m)
    omega
  have h4 : (0 : ℤ) < -m := by exact_mod_cast (by push_cast; linarith : (0 : ℝ) < ((-m : ℤ) : ℝ))
  omega

end PaperVerify.MLZero
