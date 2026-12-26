import ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Log-mean temperature difference from the exchanger balances (CE-04)

Theory. One-dimensional steady two-stream heat exchanger. With area coordinate `a`,
`Th' = -p U(a) (Th - Tc)` and `Tc' = q U(a) (Th - Tc)`, where `p` is the reciprocal hot capacity
rate and `q` the signed reciprocal cold capacity rate (positive for parallel flow, negative for
counterflow).

Assumptions. `p`, `q` constant, `U` continuous (it may depend on position and may change sign),
positive driving force at `a = 0`. The equations are assumed on all of `ℝ`.

Main result. The transferred duty equals `(∫ U) * logMean ΔT₀ ΔT_A` exactly, including the
balanced case `p + q = 0`. A constant coefficient `U` is not needed; the area mean suffices.

Limits shown by examples. `logMean_identity_fails_mixed_sign`: positivity cannot be dropped from
`logMean_mul_log_sub`. `variable_capacity_breaks_logMean`: with a temperature-dependent capacity
rate the formula is false.

Proof sketch. `ΔT(a) exp ((p + q) ∫₀ᵃ U)` is constant, and `(p + q) ∫ U ΔT = ΔT₀ - ΔT_A`.
Cases `p + q = 0`, `∫ U = 0`, and the generic one.

Not covered: axial conduction, multi-pass and cross-flow correction factors, transient operation,
a coefficient depending on the unknown temperatures through a differential equation for `U`.

Catalogue id: CE-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD

/-- **Exact LMTD with a position-dependent coefficient.** -/
theorem exchanger_duty_eq_logMean (U Th Tc : ℝ → ℝ) (p q A : ℝ) (hU : Continuous U)
    (hHot : ∀ a, HasDerivAt Th (-(p * (U a * (Th a - Tc a)))) a)
    (hCold : ∀ a, HasDerivAt Tc (q * (U a * (Th a - Tc a))) a)
    (hStart : 0 < Th 0 - Tc 0) :
    0 < Th A - Tc A ∧
      ∫ a in (0 : ℝ)..A, U a * (Th a - Tc a) =
        (∫ a in (0 : ℝ)..A, U a) * logMean (Th 0 - Tc 0) (Th A - Tc A) := by
  let W : ℝ → ℝ := fun a => ∫ s in (0 : ℝ)..a, U s
  have hW (a : ℝ) : HasDerivAt W (U a) a :=
    intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable _ _)
      hU.stronglyMeasurable.stronglyMeasurableAtFilter hU.continuousAt
  have hW0 : W 0 = 0 := by simp [W]
  have hGap (a : ℝ) : HasDerivAt (fun s => Th s - Tc s)
      (-((p + q) * (U a * (Th a - Tc a)))) a :=
    ((hHot a).fun_sub (hCold a)).congr_deriv (by ring)
  have hInvariant (a : ℝ) : HasDerivAt
      (fun s => (Th s - Tc s) * Real.exp ((p + q) * W s)) 0 a :=
    ((hGap a).fun_mul (((hW a).const_mul (p + q)).exp)).congr_deriv (by ring)
  have hConst := is_const_of_deriv_eq_zero (fun a => (hInvariant a).differentiableAt)
    (fun a => (hInvariant a).deriv) A 0
  rw [hW0, mul_zero, Real.exp_zero, mul_one] at hConst
  have hExpPos : 0 < Real.exp ((p + q) * W A) := Real.exp_pos _
  have hEnd : 0 < Th A - Tc A := by
    by_contra hNot
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hNot) hExpPos.le
    linarith
  refine ⟨hEnd, ?_⟩
  have hGapCont : Continuous (fun s => Th s - Tc s) :=
    continuous_iff_continuousAt.2 fun a => (hGap a).continuousAt
  have hIntegral : (p + q) * ∫ a in (0 : ℝ)..A, U a * (Th a - Tc a) =
      (Th 0 - Tc 0) - (Th A - Tc A) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := A)
      (fun a _ => hGap a)
      ((continuous_const.mul (hU.mul hGapCont)).neg.intervalIntegrable 0 A)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hFTC
    linarith
  have hLog : Real.log (Th 0 - Tc 0) - Real.log (Th A - Tc A) = (p + q) * W A := by
    rw [← hConst, Real.log_mul hEnd.ne' hExpPos.ne', Real.log_exp]
    ring
  change _ = W A * _
  by_cases hRate : p + q = 0
  · -- balanced capacity rates: the driving force is constant
    have hFlat (a : ℝ) : Th a - Tc a = Th 0 - Tc 0 := by
      refine is_const_of_deriv_eq_zero (f := fun s => Th s - Tc s)
        (fun s => (hGap s).differentiableAt) (fun s => ?_) a 0
      rw [(hGap s).deriv, hRate]
      ring
    have hFun : (fun a => U a * (Th a - Tc a)) = fun a => U a * (Th 0 - Tc 0) := by
      funext a
      rw [hFlat a]
    have hMean : logMean (Th 0 - Tc 0) (Th A - Tc A) = Th 0 - Tc 0 := by
      rw [hFlat A]
      simp [logMean]
    rw [hMean, hFun, intervalIntegral.integral_mul_const]
  · by_cases hEq : Th 0 - Tc 0 = Th A - Tc A
    · have hProduct : (p + q) * W A = 0 := by
        rw [← hLog, hEq]
        ring
      have hArea : W A = 0 := (mul_eq_zero.mp hProduct).resolve_left hRate
      rw [hEq, sub_self] at hIntegral
      rw [hArea, zero_mul]
      exact (mul_eq_zero.mp hIntegral).resolve_left hRate
    · have hMean := logMean_mul_log_sub hStart hEnd hEq
      rw [hLog, ← hIntegral] at hMean
      apply mul_left_cancel₀ hRate
      linarith

/-- Positivity is needed in `logMean_mul_log_sub`: Lean's `log (-1) = 0` breaks the identity. -/
theorem logMean_identity_fails_mixed_sign :
    logMean 1 (-1) * (Real.log 1 - Real.log (-1)) ≠ 1 - (-1) := by
  rw [Real.log_one, Real.log_neg_eq_log, Real.log_one]
  norm_num

/-- **Counterexample for a temperature-dependent capacity rate.** With `Tc = 0`, `U = 1`, `A = 1`
and hot capacity rate `C(T) = T`, the profile `T(a) = 2 - a` satisfies `C(T) T' = -U (T - Tc)`,
but the duty differs from `U A` times the log mean of the terminal differences. -/
theorem variable_capacity_breaks_logMean :
    let T : ℝ → ℝ := fun a => 2 - a
    (∀ a, ∃ T' : ℝ, HasDerivAt T T' a ∧ T a * T' = -(1 * (T a - 0))) ∧
      ∫ a in (0 : ℝ)..1, 1 * (T a - 0) ≠ 1 * 1 * logMean (T 0 - 0) (T 1 - 0) := by
  intro T
  constructor
  · intro a
    refine ⟨-1, ?_, by ring⟩
    exact (hasDerivAt_id' a).const_sub 2
  · have hCont : Continuous (fun a : ℝ => 1 * (T a - 0)) := by
      change Continuous fun a : ℝ => 1 * (2 - a - 0)
      fun_prop
    have hDuty : ∫ a in (0 : ℝ)..1, 1 * (T a - 0) = 3 / 2 := by
      have hPrim (a : ℝ) : HasDerivAt (fun s : ℝ => 2 * s - s * s / 2) (1 * (T a - 0)) a := by
        have h := ((hasDerivAt_id' a).const_mul 2).fun_sub
          (((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).div_const 2)
        refine h.congr_deriv ?_
        change _ = 1 * (2 - a - 0)
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hPrim a)
        (hCont.intervalIntegrable 0 1)]
      norm_num
    have hMean : logMean (T 0 - 0) (T 1 - 0) = 1 / Real.log 2 := by
      change logMean (2 - 0 - 0) (2 - 1 - 0) = _
      norm_num [logMean]
    rw [hDuty, hMean]
    intro hEq
    have hLog := Real.log_two_gt_d9
    have hPos : 0 < Real.log 2 := by linarith
    have hOne : 3 / 2 * Real.log 2 = 1 := by
      rw [hEq]
      field_simp
    linarith

end Coelestis.ChemicalEngineering
