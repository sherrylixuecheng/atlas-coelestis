import Coelestis.ContinuumMechanics.RayleighBenardProfileDecay

/-! A known nonzero sine energy and the conduction solution of the projected equations. -/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ContinuumMechanics

example : HasSum
    (fun n : ℕ => 2 * rayleighSineCoefficient n.succ (fun z => Real.sin (Real.pi * z)) ^ 2)
    (1 / 2 : ℝ) := by
  have hNorm : (∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) ^ 2) = 1 / 2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [intervalIntegral.mul_integral_comp_mul_left (f := fun z : ℝ => Real.sin z ^ 2),
      mul_zero, mul_one, integral_sin_sq, mul_one_div]
    simp [Real.sin_pi]
  have hMem : MemLp (fun z => Real.sin (Real.pi * z)) 2 (volume.restrict (Ioc 0 1)) :=
    PDE.Analysis.Fourier.SineSeries.memLp_interval_of_continuousOn (by fun_prop) 2
  simpa only [hNorm] using rayleigh_vertical_sine_parseval _ hMem

example : RayleighBenardProjectedEvolution 1 1 0 (fun _ _ => 0) (fun _ _ => 0) := by
  intro n
  simp [rayleighSineCoefficient, hasDerivAt_const, continuous_const]

end Coelestis.ContinuumMechanics
