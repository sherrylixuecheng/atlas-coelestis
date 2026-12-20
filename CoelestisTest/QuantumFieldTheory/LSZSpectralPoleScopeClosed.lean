import Coelestis.QuantumFieldTheory.LSZSpectralPoleScopeClosed

open Filter MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

/- A concrete integrable one-atom weight witnesses the joint-shell hypotheses. -/
example : Integrable (fun _ : ℝ => (1 : ℂ)) (Measure.dirac 0) := by
  fun_prop

example : Measurable (fun _ : ℝ => (1 : ℂ)) := measurable_const

example : (0 : ℝ) < 1 := by norm_num

example :
    (∫ t : ℝ in Ioi 0,
      Complex.exp ((Complex.I * ((0 : ℂ) - 0) - 1) * t)) = 1 := by
  simpa [lszShellKernel, Complex.I_ne_zero] using
    lsz_damped_plane_wave 0 1 0 (by norm_num)

#check lsz_spectral_pole_measure_scope_closed
#check lsz_time_amputation
#check lsz_joint_measure_shell_atom

end Coelestis.QuantumFieldTheory
