import Coelestis.QuantumFieldTheory.UnruhAcceleratedTwoPointScopeClosed

/-! QF-24 · Explicit accelerated-strip and pole-subtraction witness. -/
open Coelestis.QuantumFieldTheory

example :
    DifferentiableOn ℂ (fun z : ℂ => unruhRapidityKernel ((1 : ℂ) * z))
      {z : ℂ | -(2 * Real.pi / (1 : ℝ)) < z.im ∧ z.im < 0} := by
  exact (unruh_accelerated_scope_closed 1 0 Real.pi (by norm_num) (by positivity)
    (by nlinarith [Real.pi_pos])).1

example : ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
    ∀ᶠ z in Filter.nhds (0 : ℂ), z ≠ 0 →
      unruhRapidityKernel z = 1 / z ^ 2 + R z := by
  exact (unruh_accelerated_scope_closed 1 0 Real.pi (by norm_num) (by positivity)
    (by nlinarith [Real.pi_pos])).2.2

example : unruhRapidityKernel (Complex.log 2) = 2 := by
  rw [unruhRapidityKernel, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  norm_num
