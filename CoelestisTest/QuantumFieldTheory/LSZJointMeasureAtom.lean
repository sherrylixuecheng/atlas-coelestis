import Coelestis.QuantumFieldTheory.LSZJointMeasureAtom

/-! QF-07 · An atomic joint law on two coincident shell coordinates is a
nonzero test of simultaneous extraction. -/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

example : lszShellKernel 0 1 0 = 1 := by
  simp [lszShellKernel, Complex.I_ne_zero]

example :
    Tendsto (fun ε : ℝ =>
      ∫ s : Fin 2 → ℝ, (2 : ℂ) * ∏ i, lszShellKernel 0 ε (s i)
        ∂Measure.dirac (fun _ => 0)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  let m : Fin 2 → ℝ := fun _ => 0
  have h := lsz_joint_measure_shell_atom (Measure.dirac m) m (𝓝[>] (0 : ℝ))
    (fun _ ε => ε) (fun _ => 2) measurable_const (integrable_const _)
    (fun _ => tendsto_id)
  simpa [m, measureReal_def] using h

end Coelestis.QuantumFieldTheory
