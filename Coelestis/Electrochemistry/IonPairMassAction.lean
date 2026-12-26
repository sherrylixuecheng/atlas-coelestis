import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# EC-13 · Bjerrum integral substitution and ion-pair mass action

**Theory.** The two forms of the Bjerrum integral agree under `r = L/y`. For a 1:1 electrolyte
of analytical concentration `c` with association constant `K`, the free fraction `α` solves
`1 - α = K c α²` when activity coefficients are one. With the Debye–Hückel limiting law
`log γ± = -A √(α c)` the free concentration `x = t²` (units with `A = 1`) solves
`K t⁴ exp(-2 t) + t² = c`.

**Results.** The substitution; the unique ideal free fraction, in closed form; an example with
three free concentrations when the limiting law is used (`K = 100`, `c = 30`), so uniqueness does
not survive that activity correction without a bound on `K`.

**Proof sketch.** Change of variables in the interval integral; algebra of the positive root;
intermediate value theorem at `t = 0, 2, 4, 6` with `2.718 < e < 2.719`.

**Not covered.** Validity of the limiting law at these concentrations. The accompanying note
proves the sharp threshold `K ≤ 43.10…` for uniqueness at every `c`; it is not in this file.
Catalogue id: EC-13 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set

/-- The radial Boltzmann form and the dimensionless form of the Bjerrum integral agree. -/
theorem bjerrum_integral_substitution {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ∫ r in a..L / 2, r ^ 2 * Real.exp (L / r) =
      L ^ 3 * ∫ y in (2 : ℝ)..L / a, Real.exp y / y ^ 4 := by
  have hLa : 0 < L / a := div_pos hL ha
  have hPos : ∀ y ∈ uIcc (2 : ℝ) (L / a), 0 < y := by
    intro y hy
    exact lt_of_lt_of_le (lt_min two_pos hLa) hy.1
  have hDeriv : ∀ y ∈ uIcc (2 : ℝ) (L / a), HasDerivAt (fun y => L / y) (-L / y ^ 2) y := by
    intro y hy
    have h := (hasDerivAt_inv (hPos y hy).ne').const_mul L
    have hFun : (fun y : ℝ => L / y) = fun y => L * y⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    rw [hFun]
    exact h.congr_deriv (by ring)
  have hCont : ContinuousOn (fun y : ℝ => -L / y ^ 2) (uIcc 2 (L / a)) := by
    intro y hy
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (hPos y hy).ne')).continuousWithinAt
  have hg : ContinuousOn (fun r : ℝ => r ^ 2 * Real.exp (L / r))
      ((fun y : ℝ => L / y) '' uIcc 2 (L / a)) := by
    rintro r ⟨y, hy, rfl⟩
    have hr : L / y ≠ 0 := (div_pos hL (hPos y hy)).ne'
    exact ((continuousAt_id.pow 2).mul
      (continuousAt_const.div continuousAt_id hr).rexp).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' hDeriv hCont hg
  have hEnd : L / (L / a) = a := by
    field_simp
  rw [hEnd] at h
  have hInt : ∫ y in (2 : ℝ)..L / a,
      ((fun r : ℝ => r ^ 2 * Real.exp (L / r)) ∘ fun y : ℝ => L / y) y * (-L / y ^ 2) =
      ∫ y in (2 : ℝ)..L / a, -(L ^ 3) * (Real.exp y / y ^ 4) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : y ≠ 0 := (hPos y hy).ne'
    have hBack : L / (L / y) = y := by
      field_simp
    show (L / y) ^ 2 * Real.exp (L / (L / y)) * (-L / y ^ 2) = -(L ^ 3) * (Real.exp y / y ^ 4)
    rw [hBack]
    field_simp
  rw [hInt, intervalIntegral.integral_const_mul] at h
  rw [intervalIntegral.integral_symm, ← h]
  ring

/-- Ideal mass action has exactly one free fraction in `(0, 1)`. -/
theorem ionPair_freeFraction_unique {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃! α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α = K * c * α ^ 2 := by
  have hb : 0 < K * c := mul_pos hK hc
  have hRad : 0 ≤ 1 + 4 * (K * c) := by positivity
  have hs2 := Real.sq_sqrt hRad
  have hs : 1 < √(1 + 4 * (K * c)) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  set s := √(1 + 4 * (K * c)) with hsDef
  refine ⟨2 / (1 + s), ⟨by positivity, ?_, ?_⟩, ?_⟩
  · rw [div_lt_one (by linarith)]
    linarith
  · have hne : 1 + s ≠ 0 := by linarith
    have hKc : K * c = (s ^ 2 - 1) / 4 := by linarith
    rw [hKc]
    field_simp
    ring
  · rintro β ⟨hβ, hβ1, hEq⟩
    have hne : 1 + s ≠ 0 := by linarith
    have hKc : K * c = (s ^ 2 - 1) / 4 := by linarith
    rw [hKc] at hEq
    have hFac : (β * (1 + s) - 2) * (β * (s - 1) + 2) = 0 := by nlinarith
    have hSecond : β * (s - 1) + 2 ≠ 0 := by
      have : 0 < β * (s - 1) := mul_pos hβ (by linarith)
      linarith
    have hFirst : β * (1 + s) - 2 = 0 := (mul_eq_zero.mp hFac).resolve_right hSecond
    rw [eq_div_iff hne]
    linarith

/-- With Debye–Hückel limiting-law activities the mass-action equation can have three free
concentrations `x = t²` below the analytical concentration `30`. -/
theorem ionPair_limitingLaw_three_solutions :
    ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ ^ 2 < 30 ∧
      100 * t₁ ^ 4 * Real.exp (-2 * t₁) + t₁ ^ 2 = 30 ∧
      100 * t₂ ^ 4 * Real.exp (-2 * t₂) + t₂ ^ 2 = 30 ∧
      100 * t₃ ^ 4 * Real.exp (-2 * t₃) + t₃ ^ 2 = 30 := by
  let f : ℝ → ℝ := fun t => 100 * t ^ 4 * Real.exp (-2 * t) + t ^ 2
  have hf : Continuous f := by
    show Continuous fun t : ℝ => 100 * t ^ 4 * Real.exp (-2 * t) + t ^ 2
    fun_prop
  have hLow := Real.exp_one_gt_d9
  have hHigh := Real.exp_one_lt_d9
  have hPow : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    intro n
    rw [← Real.exp_natCast_mul, mul_one]
  have hf0 : f 0 < 30 := by
    show 100 * (0 : ℝ) ^ 4 * Real.exp (-2 * 0) + 0 ^ 2 < 30
    norm_num
  have hf2 : 30 < f 2 := by
    have hE : Real.exp (-2 * 2) * Real.exp 1 ^ 4 = 1 := by
      rw [← hPow 4, ← Real.exp_add]
      norm_num
    have hB : Real.exp 1 ^ 4 < 60 := by
      calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le hHigh.le 4
        _ < 60 := by norm_num
    have hP := Real.exp_pos (-2 * 2 : ℝ)
    have hQ : 1 < Real.exp (-2 * 2) * 60 := by nlinarith
    show 30 < 100 * (2 : ℝ) ^ 4 * Real.exp (-2 * 2) + 2 ^ 2
    nlinarith
  have hf4 : f 4 < 30 := by
    have hE : Real.exp (-2 * 4) * Real.exp 1 ^ 8 = 1 := by
      rw [← hPow 8, ← Real.exp_add]
      norm_num
    have hB : 2500 < Real.exp 1 ^ 8 := by
      calc (2500 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) hLow.le 8
    have hP := Real.exp_pos (-2 * 4 : ℝ)
    have hQ : Real.exp (-2 * 4) * 2500 < 1 := by nlinarith
    show 100 * (4 : ℝ) ^ 4 * Real.exp (-2 * 4) + 4 ^ 2 < 30
    nlinarith
  have hf6 : 30 < f 6 := by
    have hP := Real.exp_pos (-2 * 6 : ℝ)
    show 30 < 100 * (6 : ℝ) ^ 4 * Real.exp (-2 * 6) + 6 ^ 2
    nlinarith
  obtain ⟨t₁, ht₁, he₁⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num)
    hf.continuousOn (show (30 : ℝ) ∈ Icc (f 0) (f 2) from ⟨hf0.le, hf2.le⟩)
  obtain ⟨t₂, ht₂, he₂⟩ := intermediate_value_Icc' (show (2 : ℝ) ≤ 4 by norm_num)
    hf.continuousOn (show (30 : ℝ) ∈ Icc (f 4) (f 2) from ⟨hf4.le, hf2.le⟩)
  obtain ⟨t₃, ht₃, he₃⟩ := intermediate_value_Icc (show (4 : ℝ) ≤ 6 by norm_num)
    hf.continuousOn (show (30 : ℝ) ∈ Icc (f 4) (f 6) from ⟨hf4.le, hf6.le⟩)
  have h0 : t₁ ≠ 0 := by
    intro h
    rw [h] at he₁
    linarith
  have h12 : t₁ ≠ 2 := by
    intro h
    rw [h] at he₁
    linarith
  have h24 : t₂ ≠ 4 := by
    intro h
    rw [h] at he₂
    linarith
  have hPos₁ : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h0)
  have hLt₁ : t₁ < 2 := lt_of_le_of_ne ht₁.2 h12
  have hLt₂ : t₂ < 4 := lt_of_le_of_ne ht₂.2 h24
  have hPos₃ : 0 < t₃ := by linarith [ht₃.1]
  have hTerm : 0 < 100 * t₃ ^ 4 * Real.exp (-2 * t₃) := by positivity
  have he₃' : 100 * t₃ ^ 4 * Real.exp (-2 * t₃) + t₃ ^ 2 = 30 := he₃
  exact ⟨t₁, t₂, t₃, hPos₁, by linarith [ht₂.1], by linarith [ht₃.1], by linarith,
    he₁, he₂, he₃⟩

end Coelestis.Electrochemistry
