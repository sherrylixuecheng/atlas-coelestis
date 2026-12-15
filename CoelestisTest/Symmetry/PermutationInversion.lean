import Coelestis.Symmetry.PermutationInversion
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for SY-15

One species contains two interchangeable nuclei. The four labelled configurations are
indexed by the complete permutation–inversion group. The component label is the product
of the permutation sign and the inversion flag. From the identity configuration, the
combined swap–inversion is feasible, while either operation alone changes the component.
This is a discrete test model with an explicit nonidentity feasible operation.
-/

namespace Coelestis.Symmetry.Test.PermutationInversion

open Coelestis.Symmetry

private abbrev NuclearLabels : Unit → Type := fun _ => Fin 2
private abbrev G := PermutationInversion NuclearLabels

private noncomputable def componentOf : G →* ℤˣ where
  toFun g := Equiv.Perm.sign (g.1 ()) * g.2
  map_one' := by simp
  map_mul' g h := by
    change Equiv.Perm.sign (g.1 () * h.1 ()) * (g.2 * h.2) =
      (Equiv.Perm.sign (g.1 ()) * g.2) * (Equiv.Perm.sign (h.1 ()) * h.2)
    rw [map_mul, mul_mul_mul_comm]

noncomputable local instance : MulAction G ℤˣ := MulAction.compHom ℤˣ componentOf

private theorem componentOf_equivariant (g x : G) :
    componentOf (g • x) = g • componentOf x :=
  map_mul componentOf g x

private def swapNuclei : ∀ s : Unit, Equiv.Perm (NuclearLabels s) :=
  fun _ => Equiv.swap 0 1

private theorem sign_swapNuclei : Equiv.Perm.sign (swapNuclei ()) = -1 :=
  Equiv.Perm.sign_swap (by decide)

private theorem feasible_iff (g : G) :
    g ∈ molecularSymmetryGroup (N := NuclearLabels) (1 : ℤˣ) ↔ componentOf g = 1 := by
  simpa [smul_eq_mul] using
    mem_molecularSymmetryGroup_iff componentOf componentOf_equivariant (1 : G) g

private theorem combined_feasible :
    (swapNuclei, -1) ∈ molecularSymmetryGroup (N := NuclearLabels) (1 : ℤˣ) := by
  rw [feasible_iff]
  change Equiv.Perm.sign (swapNuclei ()) * (-1 : ℤˣ) = 1
  simp [sign_swapNuclei]

example : (swapNuclei, 1) ∉ molecularSymmetryGroup (N := NuclearLabels) (1 : ℤˣ) := by
  rw [feasible_iff]
  change Equiv.Perm.sign (swapNuclei ()) * (1 : ℤˣ) ≠ 1
  rw [sign_swapNuclei, mul_one]
  decide

example : (1, -1) ∉ molecularSymmetryGroup (N := NuclearLabels) (1 : ℤˣ) := by
  rw [feasible_iff]
  change Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) * (-1 : ℤˣ) ≠ 1
  rw [map_one, one_mul]
  decide

example : Nat.card (molecularSymmetryGroup (N := NuclearLabels) (1 : ℤˣ)) ∣ 4 := by
  simpa [NuclearLabels, Nat.factorial] using
    molecularSymmetryGroup_card_dvd (N := NuclearLabels) (1 : ℤˣ)

example : Commute (-1 : ℤˣ) (MonoidHom.snd _ _ ((swapNuclei, -1) : G)) :=
  molecularSymmetryGroup_commutes (MonoidHom.snd _ _) (-1 : ℤˣ)
    (fun _ => Commute.all _ _) (Commute.all _ _) 1 ⟨(swapNuclei, -1), combined_feasible⟩

end Coelestis.Symmetry.Test.PermutationInversion
