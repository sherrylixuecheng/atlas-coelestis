import CoelestisStatements.QuantumDynamics.DysonAbsoluteConvergence

/-!
# QD-11 · The sum of the time-ordered Dyson series solves the evolution equation

For a continuous generator on a bounded forward time interval, its ordered
coefficients define a propagator initialized at the identity. A factorial
majorant bounds the series of derivatives uniformly, so differentiation
recovers left multiplication by the generator in the interval interior.
The convergence radius of the Magnus logarithm is a further question.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Nat

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Sum the ordered coefficients at the requested time. -/
noncomputable def dysonEvolution (A : ℝ → B) (t : ℝ) : B :=
  ∑' n, dysonOrderedTerm A n t

/-- The Dyson evolution starts at the identity. -/
theorem dysonEvolution_zero (A : ℝ → B) : dysonEvolution A 0 = 1 := by
  have h (n : ℕ) : dysonOrderedTerm A n 0 = if n = 0 then 1 else 0 := by
    cases n <;> simp [dysonOrderedTerm]
  simp [dysonEvolution, h, tsum_ite_eq]

/-- Differentiation of the convergent Dyson series gives the original ODE. -/
theorem dysonEvolution_hasDerivAt [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  let d : ℕ → ℝ → B
    | 0 => fun _ => 0
    | n + 1 => fun s => A s * dysonOrderedTerm A n s
  let u : ℕ → ℝ
    | 0 => 0
    | n + 1 => M * ((M * T)^n / (n ! : ℝ))
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact (Real.summable_pow_div_factorial (M * T)).mul_left M
  have hd (n : ℕ) (s : ℝ) (_ : s ∈ Ioo 0 T) :
      HasDerivAt (dysonOrderedTerm A n) (d n s) s := by
    cases n with
    | zero => exact hasDerivAt_const s 1
    | succ n =>
      have h := hA.mul (continuous_dysonOrderedTerm A hA n)
      exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
        h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hb (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖d n s‖ ≤ u n := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    cases n with
    | zero => simp [d, u]
    | succ n =>
      change ‖A s * dysonOrderedTerm A n s‖ ≤ _
      calc
        _ ≤ ‖A s‖ * ‖dysonOrderedTerm A n s‖ := norm_mul_le _ _
        _ ≤ M * ((M * s)^n / (n ! : ℝ)) :=
          mul_le_mul (hBound s hs')
            (dysonOrderedTerm_norm_le A hA T M hM hBound n s hs') (norm_nonneg _) hM
        _ ≤ u (n + 1) := by
          change _ ≤ M * ((M * T)^n / (n ! : ℝ))
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg hM hs.1.le)
                (mul_le_mul_of_nonneg_left hs.2.le hM) n) (by positivity)) hM
  have hsum : Summable (fun n => dysonOrderedTerm A n t) :=
    (summable_norm_dysonOrderedTerm A hA T M hM hBound t ⟨ht.1.le, ht.2.le⟩).of_norm
  have hdSum : Summable (fun n => d n t) :=
    Summable.of_norm_bounded hu (fun n => hb n t ht)
  have hDerivative : (∑' n, d n t) = A t * dysonEvolution A t := by
    rw [hdSum.tsum_eq_zero_add]
    simpa only [d, zero_add, dysonEvolution] using hsum.tsum_mul_left (A t)
  rw [← hDerivative]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hb ht hsum ht

/-! A scope-closed assembly of the finite-interval Dyson result.  This is the
forward interior ODE statement supplied by the ordered-series construction.
It does not assert a logarithm, a Magnus expansion, or the sharp π criterion. -/
theorem dysonEvolution_initial_and_ode [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    dysonEvolution A 0 = 1 ∧
      HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  exact ⟨dysonEvolution_zero A, dysonEvolution_hasDerivAt A hA T M hM hBound t ht⟩

end Coelestis.QuantumDynamics
