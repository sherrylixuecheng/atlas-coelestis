import Mathlib

/-!
# QF-13 · One-loop QED beta coefficient from vacuum polarization

Use the massless one-loop vacuum-polarization logarithm in its
Feynman-parameter form, with t = log(μ/μ₀). Integrating the parameter
weight gives the one-loop inverse-charge-square correction
−t/(6π²). Differentiating the corresponding positive running charge
gives de/dt = e³/(12π²). Deriving the polarization tensor and its
coefficient directly from regulated diagrams is separate.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- One-loop logarithmic change in inverse charge squared. -/
noncomputable def qedPolarizationLog (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi^2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) * (2 * t)

/-- Evaluate the Feynman-parameter weight of the scale logarithm. -/
theorem qed_polarization_log_eval (t : ℝ) : qedPolarizationLog t = t / (6 * Real.pi^2) := by
  let F (x : ℝ) := t * (x^2 - (2 / 3) * x^3)
  have hF (x : ℝ) : HasDerivAt F (x * (1 - x) * (2 * t)) x := by
    dsimp [F]
    apply ((((hasDerivAt_id x).pow 2).sub
      (((hasDerivAt_id x).pow 3).const_mul (2 / 3))).const_mul t).congr_deriv
    simp [id]
    <;> ring
  have hC : Continuous (fun x : ℝ => x * (1 - x) * (2 * t)) := by fun_prop
  rw [qedPolarizationLog, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hC.intervalIntegrable 0 1)]
  dsimp [F]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Positive charge associated to the one-loop inverse-charge-square flow. -/
noncomputable def qedOneLoopCharge (e₀ t : ℝ) : ℝ :=
  (Real.sqrt (e₀⁻¹^2 - qedPolarizationLog t))⁻¹

/-- One-loop beta function in logarithmic scale, on the positive branch
before the inverse-charge-square reaches zero. -/
theorem qed_one_loop_beta (e₀ t : ℝ) (hBranch : 0 < e₀⁻¹^2 - qedPolarizationLog t) :
    HasDerivAt (qedOneLoopCharge e₀) ((qedOneLoopCharge e₀ t)^3 / (12 * Real.pi^2)) t := by
  unfold qedOneLoopCharge
  simp_rw [qed_polarization_log_eval] at *
  let R (u : ℝ) := e₀⁻¹^2 - u / (6 * Real.pi^2)
  have hR : HasDerivAt R (-(1 / (6 * Real.pi^2))) t := by
    simpa only [R, id_eq, one_div] using (((hasDerivAt_id t).div_const (6 * Real.pi^2)).const_sub (e₀⁻¹^2))
  have ht : 0 < R t := hBranch
  have hS : Real.sqrt (R t) ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h := (hR.sqrt ht.ne').inv hS
  apply h.congr_deriv
  change - (-(1 / (6 * Real.pi^2)) / (2 * Real.sqrt (R t))) /
      (Real.sqrt (R t))^2 = (Real.sqrt (R t))⁻¹^3 / (12 * Real.pi^2)
  field_simp [Real.pi_ne_zero, hS]
  <;> ring

theorem qed_one_loop_charge_pos (e₀ t : ℝ) (hBranch : 0 < e₀⁻¹^2 - qedPolarizationLog t) :
    0 < qedOneLoopCharge e₀ t := by
  unfold qedOneLoopCharge
  exact inv_pos.mpr (Real.sqrt_pos.2 hBranch)

end Coelestis.QuantumFieldTheory
