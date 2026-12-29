import CoelestisStatements.QuantumFieldTheory.LSZJointSpectralGapRate

/-! QF-07 · Nonzero regulated kernels and a joint atom with only one off-shell leg. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory
open scoped BigOperators

private def shell : Fin 2 → ℝ := ![0, 0]
private def atom : Fin 2 → ℝ := ![0, 2]
private noncomputable def widths : Fin 2 → ℝ := ![1, 1 / 2]

example : ‖lszShellKernel 0 (1 / 2) 2‖ ≤ 1 / 4 := by
  have h := lsz_shell_kernel_norm_le_of_gap (m := 0) (s := 2) (ε := 1 / 2) (δ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example :
    ‖∫ s, (1 : ℂ) * ∏ i, lszShellKernel (shell i) (widths i) (s i)
      ∂Measure.dirac atom‖ ≤ 1 / 2 := by
  have hSep : ∀ᵐ s ∂Measure.dirac atom, s = shell ∨ ∃ i, (2 : ℝ) ≤ |s i - shell i| := by
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact Or.inr ⟨1, by norm_num [atom, shell]⟩
  have hPos : ∀ i, 0 < widths i := by
    intro i
    fin_cases i <;> norm_num [widths]
  have hMax : ∀ i, widths i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [widths]
  have hNe : atom ≠ shell := by
    intro h
    have hCoord := congrFun h (1 : Fin 2)
    norm_num [atom, shell] at hCoord
  have h := lsz_joint_measure_shell_gap_rate (Measure.dirac atom) shell widths
    (fun _ => (1 : ℂ)) measurable_const (integrable_const _)
    (εmax := 1) (by norm_num) (by norm_num) hPos hMax hSep
  simpa [measureReal_def, hNe, MeasureTheory.integral_dirac] using h

end Coelestis.QuantumFieldTheory
