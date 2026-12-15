import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Gronwall closure

A scalar integral inequality is the final analytic step in the Track X upper
estimate. This file proves that step in the Lean kernel for continuous
nonnegative trajectories.
-/

open Filter Topology Set
open scoped Interval

namespace BoltzmannGaussian

/-- Continuous nonnegative integral Gronwall inequality on `[0,T]`. -/
theorem integralGronwallZero
    {f : ℝ → ℝ} {A K T : ℝ}
    (_hT : 0 ≤ T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hf : Continuous f)
    (hfnonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hineq : ∀ t ∈ Icc 0 T, f t ≤ A + K * ∫ s in 0..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ A * Real.exp (K * t) := by
  let F : ℝ → ℝ := fun t => A + K * ∫ s in 0..t, f s
  have hFderiv : ∀ x : ℝ, HasDerivAt F (K * f x) x := by
    intro x
    have hint : HasDerivAt (fun t => ∫ s in 0..t, f s) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa [F, mul_comm] using (hint.const_mul K).const_add A
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.2 fun x => (hFderiv x).continuousAt
  have hFnonneg : ∀ x ∈ Icc 0 T, 0 ≤ F x := by
    intro x hx
    exact (hfnonneg x hx).trans (hineq x hx)
  have hboundDeriv : ∀ x ∈ Ico 0 T, ‖K * f x‖ ≤ K * ‖F x‖ + 0 := by
    intro x hx
    have hfx := hfnonneg x ⟨hx.1, hx.2.le⟩
    have hle := hineq x ⟨hx.1, hx.2.le⟩
    have hFx := hFnonneg x ⟨hx.1, hx.2.le⟩
    rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hK hfx), abs_of_nonneg hFx]
    exact mul_le_mul_of_nonneg_left hle hK
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (E := ℝ) (δ := A) (K := K) (ε := 0) (a := 0) (b := T)
    hFcont.continuousOn
    (fun x _hx => (hFderiv x).hasDerivWithinAt)
    (by simp [F, abs_of_nonneg hA]) hboundDeriv
  intro t ht
  calc
    f t ≤ F t := hineq t ht
    _ ≤ ‖F t‖ := by simpa [Real.norm_eq_abs] using le_abs_self (F t)
    _ ≤ gronwallBound A K 0 (t - 0) := hgr t ht
    _ = A * Real.exp (K * t) := by simp [gronwallBound_ε0]

/-- Track X upper closure from the post-Duhamel scalar integral inequality. -/
theorem upperLocalizationFromMildIntegralInequality
    {D : ℝ → ℝ} {rate dataNorm K T : ℝ}
    (hT : 0 ≤ T) (hrate : 0 ≤ rate) (hdata : 0 ≤ dataNorm) (hK : 0 ≤ K)
    (hD : Continuous D)
    (hDnonneg : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hineq : ∀ t ∈ Icc 0 T,
      D t ≤ rate * dataNorm + K * ∫ s in 0..t, D s) :
    ∀ t ∈ Icc 0 T,
      D t ≤ rate * Real.exp (K * t) * dataNorm := by
  have hA : 0 ≤ rate * dataNorm := mul_nonneg hrate hdata
  have hgr := integralGronwallZero hT hA hK hD hDnonneg hineq
  intro t ht
  calc
    D t ≤ (rate * dataNorm) * Real.exp (K * t) := hgr t ht
    _ = rate * Real.exp (K * t) * dataNorm := by ring

end BoltzmannGaussian
