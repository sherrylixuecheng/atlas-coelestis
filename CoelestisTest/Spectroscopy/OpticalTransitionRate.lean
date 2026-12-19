import Coelestis.Spectroscopy.OpticalTransitionRate

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- With a constant resonant dipole the linear amplitude grows as t.
This gives nonzero excitation from nonzero forcing. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (T : ℂ) = ∫ t in Set.Icc (0 : ℝ) T,
      demodulatedDipole (fun (_ : Unit) (_ : ℝ) => 1) 0 () t := by
  simpa [demodulatedDipole, dipolePeriodogramPhase] using
    (weak_drive_amplitude_from_ode (fun (_ : Unit) (_ : ℝ) => 1)
      (fun _ t => (t : ℂ)) 0 1 (fun _ => continuous_const) (by simp)
      (fun _ t => by
        simpa [demodulatedDipole, dipolePeriodogramPhase, Complex.real_smul] using
          (hasDerivAt_id' t).smul_const (1 : ℂ)) () hT)

end Coelestis.Spectroscopy
