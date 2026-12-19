import Coelestis.Microstructure.GrooveKernelProfile

open Coelestis.Microstructure

example (K : ℝ → ℝ) (x : ℝ) : grooveProfile K 0 x = 0 := by
  simp [grooveProfile]

example (s x : ℝ) : grooveProfile (fun _ => 0) s x = 0 := by
  simp [grooveProfile, grooveTail]
