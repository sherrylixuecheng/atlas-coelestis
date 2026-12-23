import Coelestis.Microstructure.GrooveKernelEquation

open Coelestis.Microstructure
open scoped SchwartzMap

example (f : 𝓢(ℝ, ℂ)) : grooveFreq f 0 = 0 := by simp [groove_freq_apply]

example (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (grooveRealKernel f) x = grooveRealKernel (grooveFreq f) x :=
  (groove_real_kernel_deriv f x).deriv

/-- Known answer away from zero frequency: the multiplier at `ξ = 3` is `−6πi`. -/
example (f : 𝓢(ℝ, ℂ)) : grooveFreq f 3 = -6 * (Real.pi : ℂ) * Complex.I * f 3 := by
  rw [groove_freq_apply]
  push_cast
  ring

/-- Applying the multiplier twice at `ξ = 2` gives `(−4πi)² = −16π²`. -/
example (f : 𝓢(ℝ, ℂ)) : grooveFreq (grooveFreq f) 2 = -16 * (Real.pi : ℂ) ^ 2 * f 2 := by
  rw [groove_freq_apply, groove_freq_apply]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
