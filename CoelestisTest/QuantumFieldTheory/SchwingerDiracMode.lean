import Coelestis.QuantumFieldTheory.SchwingerDiracMode

/-! QF-25 · Zero amplitudes solve the centered equations; at a crossing the
curvature at unit slope and transverse mass has the expected complex sign. -/

open Coelestis.QuantumFieldTheory

example (k : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 0 := by
  simpa using (schwinger_centered_spinor_system 1 k 2 (by norm_num)
    (fun _ => 0) (fun _ => 0)
    (fun s => by simpa using hasDerivAt_const s (0 : ℂ))
    (fun s => by simpa using hasDerivAt_const s (0 : ℂ)) 0).1

example :
    HasDerivAt (fun t : ℝ => -Complex.I *
      ((↑(1 * t) : ℂ) * (1 : ℂ) + (1 : ℝ) * (-Complex.I * (t : ℂ))))
      (-1 - Complex.I) 0 := by
  have hu : HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 0 := hasDerivAt_const 0 1
  have hv : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I))
  have h := schwinger_spinor_upper_second_derivative 1 1
    (fun _ => (1 : ℂ)) (fun t => -Complex.I * (t : ℂ)) 0
    (by simpa using hu) (by simpa using hv)
  convert h using 1 <;> norm_num <;> ring
