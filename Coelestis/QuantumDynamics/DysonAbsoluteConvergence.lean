import Mathlib

/-!
# QD-11 · Absolute convergence of the ordered Dyson coefficients

For continuous generators in a real normed algebra, recursively integrate
the products A(s)Dₙ(s). A constant norm bound M on [0,T] gives
‖Dₙ(t)‖ ≤ (Mt)ⁿ/n!, by induction on the number of time orderings.
The Dyson series therefore converges absolutely in a Banach algebra.
The Magnus logarithm and its sharp π convergence bound are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Nat

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The time-ordered integrals, recursively over the latest of n ordered times. -/
noncomputable def dysonOrderedTerm (A : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in 0..t, A s * dysonOrderedTerm A n s

/-- All ordered coefficient paths are continuous for a continuous generator. -/
theorem continuous_dysonOrderedTerm (A : ℝ → B) (hA : Continuous A) (n : ℕ) :
    Continuous (dysonOrderedTerm A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h := hA.mul ih
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

/-- Factorial majorant under a uniform generator norm bound on the observation interval. -/
theorem dysonOrderedTerm_norm_le [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖dysonOrderedTerm A n t‖ ≤ (M * t)^n / (n ! : ℝ) := by
  induction n generalizing t with
  | zero => simp [dysonOrderedTerm]
  | succ n ih =>
    change ‖∫ s in 0..t, A s * dysonOrderedTerm A n s‖ ≤ _
    let c := M ^ (n + 1) / (n ! : ℝ)
    have hcn : Continuous (fun s : ℝ => c * s^n) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (hcn.intervalIntegrable 0 t)).trans ?_
    · filter_upwards with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc
        _ ≤ ‖A s‖ * ‖dysonOrderedTerm A n s‖ := norm_mul_le _ _
        _ ≤ M * ((M * s)^n / (n ! : ℝ)) :=
          mul_le_mul (hBound s hsT) (ih s hsT) (norm_nonneg _) hM
        _ = c * s^n := by dsimp [c]; rw [pow_succ, mul_pow]; ring
    · rw [intervalIntegral.integral_const_mul, integral_pow]
      have hn : (n ! : ℝ) ≠ 0 := by positivity
      have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      dsimp [c]
      field_simp
      ring_nf
      exact le_rfl

/-- Absolute convergence of the time-ordered series on bounded positive intervals. -/
theorem summable_norm_dysonOrderedTerm [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Summable (fun n => ‖dysonOrderedTerm A n t‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => dysonOrderedTerm_norm_le A hA T M hM hBound n t ht)
    (Real.summable_pow_div_factorial (M * t))

end Coelestis.QuantumDynamics
