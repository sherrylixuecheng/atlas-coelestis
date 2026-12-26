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

Catalogue id QF-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- **QF-14 · Contraction from boundedness and the reflection Cauchy–Schwarz inequality.** -/
theorem reflection_contraction (f : ℝ → ℝ) (bound : ℝ) (hNonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hBound : ∀ t, 0 ≤ t → f t ≤ bound) (hSchwarz : ∀ t, 0 ≤ t → f t ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 := by
  rcases (hNonneg 0 le_rfl).eq_or_lt with hZero | hPos
  · have h := hSchwarz t ht
    rw [← hZero, zero_mul] at h
    have hft : f t = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))
    rw [hft, ← hZero]
  · have hIter : ∀ n : ℕ, ∀ s, 0 ≤ s → (f s / f 0) ^ 2 ^ n ≤ f (2 ^ n * s) / f 0 := by
      intro n
      induction n with
      | zero =>
        intro s _
        simp
      | succ n ih =>
        intro s hs
        have hStep : (f s / f 0) ^ 2 ≤ f (2 * s) / f 0 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) hPos]
          nlinarith [mul_le_mul_of_nonneg_right (hSchwarz s hs) hPos.le]
        calc (f s / f 0) ^ 2 ^ (n + 1) = ((f s / f 0) ^ 2) ^ 2 ^ n := by
              rw [← pow_mul, pow_succ']
          _ ≤ (f (2 * s) / f 0) ^ 2 ^ n := pow_le_pow_left₀ (sq_nonneg _) hStep _
          _ ≤ f (2 ^ n * (2 * s)) / f 0 := ih (2 * s) (by linarith)
          _ = f (2 ^ (n + 1) * s) / f 0 := by
              congr 2
              ring
    by_contra hGt
    have hRatio : 1 < f t / f 0 := (one_lt_div hPos).2 (not_le.1 hGt)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (bound / f 0) hRatio
    have h1 : (f t / f 0) ^ m ≤ (f t / f 0) ^ 2 ^ m :=
      pow_le_pow_right₀ hRatio.le Nat.lt_two_pow_self.le
    have h2 := hIter m t ht
    have h3 : f (2 ^ m * t) / f 0 ≤ bound / f 0 :=
      div_le_div_of_nonneg_right (hBound _ (by positivity)) hPos.le
    linarith

/-- **QF-14 · The bound cannot be dropped.** -/
theorem reflection_contraction_needs_bound :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t) ∧
      (∀ t : ℝ, 0 ≤ t → Real.exp t ^ 2 ≤ Real.exp 0 * Real.exp (2 * t)) ∧
      ¬ Real.exp 1 ≤ Real.exp 0 := by
  refine ⟨fun t _ => (Real.exp_pos t).le, fun t _ => ?_, ?_⟩
  · rw [← Real.exp_add, ← Real.exp_natCast_mul]
    apply le_of_eq
    congr 1
    push_cast
    ring
  · rw [Real.exp_le_exp]
    norm_num

end Coelestis.QuantumFieldTheory
