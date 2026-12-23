import Coelestis.Spectroscopy.OpticalTransitionRate

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-!
# Tests for SP-20 · Weak-drive transition amplitude

With a constant resonant dipole and coupling `g = 1` the amplitude `a(t) = t` satisfies the drive
equation, so `weak_drive_amplitude_from_ode` gives nonzero excitation from nonzero forcing; at
`T = 2` the amplitude is `2`.

Not covered: a concrete stationary random dipole process for `weak_drive_absorption_rate` and
`stationary_dipole_spectrum_nonnegative` (an integrable autocorrelation needs a genuinely random
process, e.g. a random frequency with a Gaussian law).
-/

/-- With a constant resonant dipole the linear amplitude grows as t.
This gives nonzero excitation from nonzero forcing. -/
private theorem linear_growth (T : ℝ) (hT : 0 ≤ T) :
    (T : ℂ) = ∫ t in Set.Icc (0 : ℝ) T,
      demodulatedDipole (fun (_ : Unit) (_ : ℝ) => 1) 0 () t := by
  simpa [demodulatedDipole, dipolePeriodogramPhase] using
    (weak_drive_amplitude_from_ode (fun (_ : Unit) (_ : ℝ) => 1)
      (fun _ t => (t : ℂ)) 0 1 (fun _ => continuous_const) (by simp)
      (fun _ t => by
        simpa [demodulatedDipole, dipolePeriodogramPhase, Complex.real_smul] using
          (hasDerivAt_id' t).smul_const (1 : ℂ)) () hT)

-- Concrete time `T = 2`.
example : ((2 : ℝ) : ℂ) = ∫ t in Set.Icc (0 : ℝ) 2,
    demodulatedDipole (fun (_ : Unit) (_ : ℝ) => 1) 0 () t :=
  linear_growth 2 (by norm_num)

/-- A dipole oscillating at the probe frequency `ν = 5` with amplitude `3`:
`D(t) = 3 exp(2π i · 5 t)`. -/
private noncomputable def D5 : Unit → ℝ → ℂ :=
  fun _ t => 3 * Complex.exp (↑(2 * Real.pi * t * 5) * Complex.I)

/-- Demodulating at the resonant probe frequency removes the carrier: the result is `3`. -/
private theorem demod5 (ω : Unit) (t : ℝ) : demodulatedDipole D5 5 ω t = 3 := by
  simp only [demodulatedDipole, dipolePeriodogramPhase, D5]
  rw [mul_left_comm, ← Complex.exp_add,
    show (↑(-2 * Real.pi * t * 5) * Complex.I + ↑(2 * Real.pi * t * 5) * Complex.I : ℂ) = 0 by
      push_cast; ring,
    Complex.exp_zero, mul_one]

/-- Known answer with coupling `g = 2`: the amplitude `a(t) = 6 t` solves the drive equation,
so at `T = 2` the theorem gives `12 = 2 · ∫₀² 3 dt`. -/
example : (2 : ℝ) • (6 : ℂ) = 2 * ∫ t in Set.Icc (0 : ℝ) 2, demodulatedDipole D5 5 () t := by
  have hDrive : ∀ (ω : Unit) (t : ℝ),
      HasDerivAt (fun t : ℝ => t • (6 : ℂ)) (2 * demodulatedDipole D5 5 ω t) t := by
    intro ω t
    rw [demod5]
    convert (hasDerivAt_id' t).smul_const (6 : ℂ) using 1
    norm_num
  exact weak_drive_amplitude_from_ode D5 (fun _ t => t • (6 : ℂ)) 5 2
    (fun _ => by unfold D5; fun_prop) (fun _ => by simp) hDrive () (by norm_num)

end Coelestis.Spectroscopy
