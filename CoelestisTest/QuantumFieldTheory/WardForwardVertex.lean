import Coelestis.QuantumFieldTheory.WardForwardVertex

open Coelestis.QuantumFieldTheory

example : (fun _ : ℝ => (1 : ℝ)) 0 = 1 := by
  exact ward_forward_vertex (fun t : ℝ => t + 2) (fun _ => 1) 1
    ((hasDerivAt_id (0 : ℝ)).add_const 2) continuousAt_const (by
      intro t _
      change t * 1 = (t + 2) - (0 + 2)
      ring)

/-- The Ward identity determines the derivative: for `K t = t² + 3t` and the continuous
vertex `Γ t = t + 3`, any derivative `dK` of `K` at `0` must equal `Γ 0 = 3`. -/
example (dK : ℝ) (hd : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * t) dK 0) : dK = 3 := by
  have h := ward_forward_vertex (fun t : ℝ => t ^ 2 + 3 * t) (fun t => t + 3) dK hd
    (by fun_prop) (fun t _ => by simp only [smul_eq_mul]; ring)
  norm_num at h
  exact h.symm
