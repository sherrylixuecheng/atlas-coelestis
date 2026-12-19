import Coelestis.AMOPhysics.GroundStateLatticePositivity

open Coelestis.AMOPhysics

example : ∀ i : Fin 2, 0 < (fun _ : Fin 2 => (1 : ℝ)) i := by
  exact discrete_gp_stationary_strict_pos (fun _ : Fin 2 => 0) (fun _ _ => 1) 3 1
    (fun _ => 1) (by norm_num) (by norm_num) ⟨0, by norm_num⟩
    (fun _ _ => Relation.ReflTransGen.single (by norm_num)) (by
      intro i
      norm_num [Fin.sum_univ_two])
