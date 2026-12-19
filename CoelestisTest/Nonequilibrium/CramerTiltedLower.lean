import Coelestis.Nonequilibrium.CramerTiltedLower

open Coelestis.Nonequilibrium

example :
    Real.exp (-(0 : ℝ) - |0| * 1) *
        (1 - (∑ i : Fin 2, (1 / 2 : ℝ) * (0 - 0) ^ 2) / 1 ^ 2) ≤
      ∑ i : Fin 2, if |(0 : ℝ) - 0| < 1 then (1 / 2 : ℝ) else 0 := by
  apply cramer_tilted_neighborhood_lower
    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 1 / 2) (fun _ => 0) 0 1 0 0
  · norm_num
  · intro i
    norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i
    simp
