import Coelestis.QuantumFieldTheory.LSZTimeSpectralReduction

/-! On-shell damped plane waves have unit amputated residue for QF-07. -/

open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

example :
    (∫ t : ℝ in Ioi 0, Complex.exp ((Complex.I * ((0 : ℂ) - 0) - 1) * t)) = 1 := by
  simpa [lszShellKernel, Complex.I_ne_zero] using lsz_damped_plane_wave 0 1 0 (by norm_num)

end Coelestis.QuantumFieldTheory
