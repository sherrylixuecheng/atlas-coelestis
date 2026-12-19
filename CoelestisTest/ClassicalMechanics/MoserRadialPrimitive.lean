import Coelestis.ClassicalMechanics.MoserRadialPrimitive

set_option autoImplicit false

open Coelestis.ClassicalMechanics

example (x : Fin 2 → ℝ) : moserRadialPrimitive (fun _ _ _ => 0) x 0 = 0 := by
  simp [moserRadialPrimitive]

example : moserRadialPrimitive
    (fun _ (i j : Fin 2) => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
    ![1, 0] 1 = 1 / 2 := by
  have h : (fun t : ℝ => t * ∑ i : Fin 2,
      (![1, 0] : Fin 2 → ℝ) i *
        (if i = 0 ∧ (1 : Fin 2) = 1 then 1 else
          if i = 1 ∧ (1 : Fin 2) = 0 then -1 else 0)) = id := by
    funext t
    norm_num [Fin.sum_univ_two]
  rw [moserRadialPrimitive, h]
  change ∫ t in (0 : ℝ)..1, t = 1 / 2
  norm_num [integral_id]
