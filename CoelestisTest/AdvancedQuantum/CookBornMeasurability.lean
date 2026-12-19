import Coelestis.AdvancedQuantum.CookBornMeasurability

open Coelestis.AdvancedQuantum

example (right : Bool) (n : ℕ) (k x : ℝ) :
    cookIterate (fun _ => 0) right (n+1) k x = cookPlaneWave right k x := by
  simp [cookIterate]

example (right : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => cookIterate (fun _ => 0) right n z.1 z.2) :=
  cook_iterate_measurable measurable_const right n
