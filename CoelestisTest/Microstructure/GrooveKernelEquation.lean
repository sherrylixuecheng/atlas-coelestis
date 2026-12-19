import Coelestis.Microstructure.GrooveKernelEquation

open Coelestis.Microstructure
open scoped SchwartzMap

example (f : 𝓢(ℝ, ℂ)) : grooveFreq f 0 = 0 := by simp [groove_freq_apply]

example (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (grooveRealKernel f) x = grooveRealKernel (grooveFreq f) x :=
  (groove_real_kernel_deriv f x).deriv
