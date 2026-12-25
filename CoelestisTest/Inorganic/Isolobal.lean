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

/-!
## Tests: replacement with a coupling error

One paired frontier orbital (energies `2 → 3`, couplings `3 → 7/2`) with a one-orbital
environment. With `δ = 1`, `ε = 1/2` and the trial state `x = 2`, `y = 1`, the bound is
`1 · 4 + 2 · (1/2) · 2 · 1 = 6`, and the energy really changes from `27` to `33`, so the bound
is attained.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic.IC10Test

private def pair : Unit ≃ Fin 1 := Equiv.ofUnique _ _

/-- Non-vacuity: all hypotheses hold together and the theorem gives the bound `6`. -/
example :
    |frontierQuadratic (fun _ : Unit => 2) (fun (_ _ : Unit) => 3) (fun _ _ => 7)
        (fun _ => 2) (fun _ => 1) -
      frontierQuadratic (fun _ : Fin 1 => 3) (fun _ (_ : Unit) => 7 / 2) (fun _ _ => 7)
        ((fun _ : Unit => (2 : ℝ)) ∘ pair.symm) (fun _ => 1)| ≤
      1 * ∑ _i : Unit, (2 : ℝ) ^ 2 +
        2 * (1 / 2) * ((∑ _i : Unit, |(2 : ℝ)|) * ∑ _j : Unit, |(1 : ℝ)|) :=
  (isolobal_replacement_of_coupling_error pair (fun _ => 2) (fun _ => 3)
    (fun _ => true) (fun _ => true) (fun _ => 1) (fun _ => 1)
    (fun _ (_ : Unit) => 3) (fun _ _ => 7 / 2) (fun _ _ => 7) 1 (1 / 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by norm_num) (fun _ => by norm_num)
    (fun _ => 2) (fun _ => 1)).2

/-- Known answer: the energies are `27` and `33`, so the change `6` attains the bound. -/
example :
    |frontierQuadratic (fun _ : Unit => 2) (fun (_ _ : Unit) => 3) (fun _ _ => 7)
        (fun _ => 2) (fun _ => 1) -
      frontierQuadratic (fun _ : Fin 1 => 3) (fun _ (_ : Unit) => 7 / 2) (fun _ _ => 7)
        (fun _ => 2) (fun _ => 1)| = 6 := by
  norm_num [frontierQuadratic, Fintype.sum_unique]

end Coelestis.Inorganic.IC10Test
