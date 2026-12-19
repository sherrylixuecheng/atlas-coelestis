import Coelestis.Microstructure.GrooveKernelSolution

open Coelestis.Microstructure

example (K : ℝ → ℝ) (B t x : ℝ) : grooveFromKernel K B 0 t x = 0 := by
  simp [grooveFromKernel, grooveProfile]

example (K : ℝ → ℝ) (s x : ℝ) :
    grooveFromKernel K 1 s 1 x = grooveProfile K s x := by
  simp [grooveFromKernel, grooveScale]
