import Coelestis.Inorganic.Isolobal
import Mathlib.Tactic.NormNum

/-! A single paired orbital with nonzero coupling to a one-orbital
environment. A unit change in the fragment energy attains the bound. -/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

private def pair : Unit ≃ Fin 1 := Equiv.ofUnique _ _

example :
    frontierQuadratic (fun _ : Unit => 2) (fun (_ _ : Unit) => 3)
      (fun _ _ => 7) (fun _ => 2) (fun _ => 1) = 27 := by
  norm_num [frontierQuadratic]

example :
    frontierQuadratic (fun _ : Fin 1 => 3) (fun _ (_ : Unit) => 3)
      (fun _ _ => 7) (fun _ => 2) (fun _ => 1) = 31 := by
  norm_num [frontierQuadratic, Fintype.sum_unique]

example :
    |frontierQuadratic (fun _ : Unit => 2) (fun (_ _ : Unit) => 3)
      (fun _ _ => 7) (fun _ => 2) (fun _ => 1) -
    frontierQuadratic (fun _ : Fin 1 => 3) (fun _ (_ : Unit) => 3)
      (fun _ _ => 7) (fun _ => 2) (fun _ => 1)| ≤ 4 := by
  simpa [Function.comp_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using (isolobal_replacement pair (fun _ => 2) (fun _ => 3)
    (fun _ => true) (fun _ => true) (fun _ => 1) (fun _ => 1)
    (fun _ (_ : Unit) => 3) (fun _ _ => 3) (fun _ _ => 7) 1
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
    (fun _ => 2) (fun _ => 1)).2

end Coelestis.Inorganic.Test
