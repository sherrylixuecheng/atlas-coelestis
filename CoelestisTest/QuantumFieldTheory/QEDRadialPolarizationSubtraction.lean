import Coelestis.QuantumFieldTheory.QEDRadialPolarizationSubtraction

/-! QF-144 · The finite cutoff has a nonzero logarithmic and rational term, and the
massive cutoff limit applies at positive mass with equal or distinct momenta. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

example : qedRadialPolarization 1 1 = Real.log 2 - 1 / 2 := by
  rw [qed_radial_polarization_eval zero_lt_one zero_le_one]
  simp only [one_add_one_eq_two, Real.log_one, sub_zero]
  ring

/-- Known answer: at equal momenta the subtracted massive coefficient tends to zero. -/
example (Q : ℝ) :
    Tendsto (fun Λ : ℝ => (1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        (qedRadialPolarization (1 ^ 2 + x * (1 - x) * Q ^ 2) Λ -
          qedRadialPolarization (1 ^ 2 + x * (1 - x) * Q ^ 2) Λ)) atTop (𝓝 0) := by
  have h := qed_massive_polarization_cutoff_limit zero_lt_one Q Q
  have hZero : ∀ x : ℝ, x * (1 - x) *
      Real.log ((1 ^ 2 + x * (1 - x) * Q ^ 2) / (1 ^ 2 + x * (1 - x) * Q ^ 2)) = 0 := by
    intro x
    rcases eq_or_ne ((1 : ℝ) ^ 2 + x * (1 - x) * Q ^ 2) 0 with hD | hD
    · rw [hD]
      simp
    · rw [div_self hD, Real.log_one, mul_zero]
  simp only [hZero, intervalIntegral.integral_zero, mul_zero] at h
  exact h
