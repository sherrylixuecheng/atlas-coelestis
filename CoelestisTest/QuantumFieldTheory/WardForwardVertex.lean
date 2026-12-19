import Coelestis.QuantumFieldTheory.WardForwardVertex

open Coelestis.QuantumFieldTheory

example : (fun _ : ℝ => (1 : ℝ)) 0 = 1 := by
  exact ward_forward_vertex (fun t : ℝ => t + 2) (fun _ => 1) 1
    ((hasDerivAt_id (0 : ℝ)).add_const 2) continuousAt_const (by
      intro t _
      change t * 1 = (t + 2) - (0 + 2)
      ring)
