import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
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
Catalogue id: EC-13 (extension). Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set

/-- The radial Boltzmann form and the dimensionless form of the Bjerrum integral agree. -/
theorem bjerrum_integral_substitution {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ∫ r in a..L / 2, r ^ 2 * Real.exp (L / r) =
      L ^ 3 * ∫ y in (2 : ℝ)..L / a, Real.exp y / y ^ 4 := by
  let f (y : ℝ) := L / y
  let df (y : ℝ) := -(L / y ^ 2)
  let g (r : ℝ) := r ^ 2 * Real.exp (L / r)
  have hY {y : ℝ} (hy : y ∈ uIcc (2 : ℝ) (L / a)) : 0 < y := by
    have hEdge : 0 < min (2 : ℝ) (L / a) := lt_min (by norm_num) (div_pos hL ha)
    exact hEdge.trans_le hy.1
  have hDeriv (y : ℝ) (hy : y ∈ uIcc (2 : ℝ) (L / a)) : HasDerivAt f (df y) y := by
    have hd := (hasDerivAt_const y L).div (hasDerivAt_id y) (hY hy).ne'
    convert hd using 1
    all_goals first | rfl | (simp only [df, id_eq]; ring)
  have hCont : ContinuousOn df (uIcc (2 : ℝ) (L / a)) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      fun y hy => pow_ne_zero 2 (hY hy).ne').neg
  have hImg {r : ℝ} (hr : r ∈ f '' uIcc (2 : ℝ) (L / a)) : r ≠ 0 := by
    obtain ⟨y, hy, rfl⟩ := hr
    exact (div_pos hL (hY hy)).ne'
  have hg : ContinuousOn g (f '' uIcc (2 : ℝ) (L / a)) :=
    (continuous_id.pow 2).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := L)).div continuousOn_id fun _ hr => hImg hr))
  have hSub := intervalIntegral.integral_comp_mul_deriv' hDeriv hCont hg
  have hF : f (L / a) = a := by dsimp [f]; field_simp
  rw [show f 2 = L / 2 by rfl, hF, intervalIntegral.integral_symm a (L / 2)] at hSub
  have hIntegrand (y : ℝ) (hy : y ∈ uIcc (2 : ℝ) (L / a)) :
      (g ∘ f) y * df y = -(L ^ 3 * (Real.exp y / y ^ 4)) := by
    dsimp [f, df, g]
    rw [show L / (L / y) = y by field_simp [(hY hy).ne', hL.ne']]
    field_simp [(hY hy).ne']
    <;> ring
  rw [intervalIntegral.integral_congr hIntegrand, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hSub
  exact neg_inj.mp hSub.symm

/-- Ideal mass action has exactly one free fraction in `(0, 1)`. -/
theorem ionPair_freeFraction_unique {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃! α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α = K * c * α ^ 2 := by
  let f (x : ℝ) := x + K * c * x ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h0 : f 0 < 1 := by norm_num [f]
  have h1 : 1 < f 1 := by
    dsimp [f]
    linarith [mul_pos hK hc]
  obtain ⟨x, hx, hEq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn ⟨h0.le, h1.le⟩
  have hx0 : 0 < x := hx.1.lt_of_ne (fun h => by rw [← h] at hEq; exact h0.ne hEq)
  have hx1 : x < 1 := hx.2.lt_of_ne (fun h => by rw [h] at hEq; exact h1.ne hEq.symm)
  have hMono : StrictMonoOn f (Ici 0) := by
    intro u hu v hv huv
    have hp := mul_nonneg (mul_pos hK hc).le
      (mul_nonneg (show 0 ≤ v - u by linarith) (add_nonneg hu hv))
    dsimp [f]
    nlinarith
  refine ⟨x, ⟨hx0, hx1, by dsimp [f] at hEq; linarith⟩, ?_⟩
  intro y hy
  exact hMono.injOn hy.1.le hx0.le ((show f y = 1 by dsimp [f]; linarith [hy.2.2]).trans hEq.symm)

/-- With Debye–Hückel limiting-law activities the mass-action equation can have three free
concentrations `x = t²` below the analytical concentration `30`. -/
theorem ionPair_limitingLaw_three_solutions :
    ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ ^ 2 < 30 ∧
      100 * t₁ ^ 4 * Real.exp (-2 * t₁) + t₁ ^ 2 = 30 ∧
      100 * t₂ ^ 4 * Real.exp (-2 * t₂) + t₂ ^ 2 = 30 ∧
      100 * t₃ ^ 4 * Real.exp (-2 * t₃) + t₃ ^ 2 = 30 := by
  let f (t : ℝ) := 100 * t ^ 4 * Real.exp (-2 * t) + t ^ 2
  let s : ℝ := Real.sqrt 30
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h0 : f 0 < 30 := by norm_num [f]
  have hPos : 0 < Real.exp 1 := Real.exp_pos _
  have heLo : (27 / 10 : ℝ) < Real.exp 1 := by
    linarith only [Real.exp_one_gt_d9]
  have heHi : Real.exp 1 < (11 / 4 : ℝ) := by
    linarith only [Real.exp_one_lt_d9]
  have h2 : 30 < f 2 := by
    have hp : Real.exp (1 : ℝ) ^ 4 < (11 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ heHi hPos.le (by decide)
    have hRewrite : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
      simpa using (Real.exp_natCast_mul 4 1)
    dsimp [f]
    norm_num only [show (-2 : ℝ) * 2 = -4 by norm_num, Real.exp_neg, hRewrite]
    have hDen : 0 < Real.exp (1 : ℝ) ^ 4 := pow_pos hPos _
    rw [show (1600 : ℝ) * (Real.exp 1 ^ 4)⁻¹ = 1600 / Real.exp 1 ^ 4 by norm_num [div_eq_mul_inv]]
    have hTerm : (26 : ℝ) < 1600 / Real.exp 1 ^ 4 := (lt_div_iff₀ hDen).2 (by nlinarith)
    norm_num at *
    linarith only [hTerm]
  have h4 : f 4 < 30 := by
    have hp : (27 / 10 : ℝ) ^ 8 < Real.exp (1 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ heLo (by norm_num) (by decide)
    have hRewrite : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
      simpa using (Real.exp_natCast_mul 8 1)
    dsimp [f]
    norm_num only [show (-2 : ℝ) * 4 = -8 by norm_num, Real.exp_neg, hRewrite]
    have hDen : 0 < Real.exp (1 : ℝ) ^ 8 := pow_pos hPos _
    rw [show (25600 : ℝ) * (Real.exp 1 ^ 8)⁻¹ = 25600 / Real.exp 1 ^ 8 by norm_num [div_eq_mul_inv]]
    have hTerm : (25600 : ℝ) / Real.exp 1 ^ 8 < 14 := (div_lt_iff₀ hDen).2 (by nlinarith)
    norm_num at *
    linarith only [hTerm]
  have hs2 : s ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 < s := by
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    by_contra! h
    nlinarith [mul_nonneg hs (show 0 ≤ 4 - s by linarith)]
  have hs : 30 < f s := by
    dsimp [f]
    rw [hs2]
    have hp : 0 < s ^ 4 := pow_pos (by linarith) _
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 100) hp) (Real.exp_pos (-2 * s))]
  have rootBetween {a b : ℝ} (hab : a ≤ b)
      (ha : f a < 30 ∧ 30 < f b ∨ 30 < f a ∧ f b < 30) :
      ∃ t : ℝ, a < t ∧ t < b ∧ f t = 30 := by
    have hr : (30 : ℝ) ∈ f '' Icc a b := by
      rcases ha with ha | ha
      · exact intermediate_value_Icc hab hf.continuousOn ⟨ha.1.le, ha.2.le⟩
      · exact intermediate_value_Icc' hab hf.continuousOn ⟨ha.2.le, ha.1.le⟩
    obtain ⟨t, ht, heq⟩ := hr
    refine ⟨t, ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_, heq⟩
    · rintro rfl
      rcases ha with ha | ha
      · exact ha.1.ne heq
      · exact ha.1.ne heq.symm
    · rintro rfl
      rcases ha with ha | ha
      · exact ha.2.ne heq.symm
      · exact ha.2.ne heq
  obtain ⟨t₁, h01, h12, he1⟩ := rootBetween (by norm_num : (0 : ℝ) ≤ 2) (Or.inl ⟨h0, h2⟩)
  obtain ⟨t₂, h22, h24, he2⟩ := rootBetween (by norm_num : (2 : ℝ) ≤ 4) (Or.inr ⟨h2, h4⟩)
  obtain ⟨t₃, h43, h3s, he3⟩ := rootBetween hs4.le (Or.inl ⟨h4, hs⟩)
  exact ⟨t₁, t₂, t₃, h01, h12.trans h22, h24.trans h43,
    (pow_lt_pow_left₀ h3s (by linarith) (by decide : (2 : ℕ) ≠ 0)).trans_eq hs2, he1, he2, he3⟩

end Coelestis.Electrochemistry
