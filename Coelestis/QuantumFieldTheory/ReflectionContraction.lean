import Mathlib.Algebra.Order.Archimedean.Basic

import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic

/-!
# QF-14 · Boundedness gives the contraction step of Osterwalder–Schrader reconstruction

Setting: `f t = ⟨x, T_{2t} x⟩ = ‖T_t x‖²` for the time translations on the reflection-positive
quotient. Cauchy–Schwarz gives `f(t)² ≤ f(0) f(2t)`.

* `reflection_contraction`: if `f` is also nonnegative and bounded on `[0, ∞)` then `f(t) ≤ f(0)`,
  that is, `T_t` is a contraction and the Hamiltonian is nonnegative.
* `reflection_contraction_needs_bound`: `f = exp` satisfies the Cauchy–Schwarz step and is not
bounded
  by `f(0)`, so a growth hypothesis is needed.

Proof idea: iterate to `(f(t)/f(0))^(2ⁿ) ≤ f(2ⁿ t)/f(0)`. This is one step of the
reconstruction; the
full theorem in four dimensions is not addressed here.

Catalogue id QF-14. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- **QF-14 · Contraction from boundedness and the reflection Cauchy–Schwarz inequality.** -/
theorem reflection_contraction (f : ℝ → ℝ) (bound : ℝ) (hNonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hBound : ∀ t, 0 ≤ t → f t ≤ bound) (hSchwarz : ∀ t, 0 ≤ t → f t ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 := by
  by_contra! hIncrease
  let step := f t - f 0
  have hStep : 0 < step := sub_pos.mpr hIncrease
  let q (n : ℕ) := f ((2 : ℝ) ^ n * t)
  have h0 := hNonneg 0 le_rfl
  have hGrowth : ∀ n : ℕ, f t + (n : ℝ) * step ≤ q n := by
    intro n
    induction n with
    | zero => simp [q]
    | succ n ih =>
        have hTime : 0 ≤ (2 : ℝ) ^ n * t := by positivity
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hq : 0 ≤ q n := hNonneg _ hTime
        have hSquare : q n ^ 2 ≤ f 0 * q (n + 1) := by
          simpa [q, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hSchwarz _ hTime
        have hGap : f 0 + step ≤ q n := by
          have hNonneg' := mul_nonneg hn hStep.le
          dsimp [step] at ih ⊢
          linarith only [ih, hNonneg']
        have hNext : q n + step ≤ q (n + 1) := by
          have hLeft := mul_nonneg (sub_nonneg.mpr hGap) hq
          have hRight := mul_nonneg hStep.le (by linarith only [hGap, hStep] : 0 ≤ q n - f 0)
          have hMul : f 0 * (q n + step) ≤ q n ^ 2 := by nlinarith only [hLeft, hRight]
          rcases h0.eq_or_lt with hZero | hPositive
          · rw [← hZero, zero_mul] at hSquare
            nlinarith only [hSquare, hq, hGap, hStep, hZero]
          · exact le_of_mul_le_mul_left (hMul.trans hSquare) hPositive
        rw [Nat.cast_succ]
        linarith only [ih, hNext]
  obtain ⟨n, hn⟩ := exists_nat_gt (bound / step)
  have hTooLarge := (div_lt_iff₀ hStep).mp hn
  have hEnd : q n ≤ bound := hBound _ (by positivity)
  have hStart := hNonneg t ht
  linarith only [hTooLarge, hGrowth n, hEnd, hStart]

/-- **QF-14 · The bound cannot be dropped.** -/
theorem reflection_contraction_needs_bound :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t) ∧
      (∀ t : ℝ, 0 ≤ t → Real.exp t ^ 2 ≤ Real.exp 0 * Real.exp (2 * t)) ∧
      ¬ Real.exp 1 ≤ Real.exp 0 := by
  refine ⟨fun t _ => (Real.exp_pos t).le, fun t _ => le_of_eq ?_, ?_⟩
  · rw [Real.exp_zero, one_mul, pow_two, ← Real.exp_add, two_mul]
  · exact (Real.exp_lt_exp.mpr zero_lt_one).not_ge

end Coelestis.QuantumFieldTheory
