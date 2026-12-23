import Coelestis.QuantumFieldTheory.WignerSectionEquivalence

/-! QF-100 · Tests for `wigner_section_change_cocycle`.

Witness: the group `Perm Bool` acting on a one-point orbit `Unit` (so the little group is the
whole group), with the two sections `s = 1` and `t = swap`. Every hypothesis is discharged.
Known answers: the section change is `t⁻¹ s = swap`, and the cocycle of the section `1` is
`g` itself, so the coboundary identity reads `swap · g = g · swap`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private lemma unit_section (u : Equiv.Perm Bool) : ∀ x : Unit, u • () = x :=
  fun _ => Subsingleton.elim _ _

example (g : Equiv.Perm Bool) :
    wignerSectionChange () (fun _ => 1) (fun _ => Equiv.swap true false)
        (fun x => unit_section 1 x) (fun x => unit_section (Equiv.swap true false) x) (g • ()) *
      wignerOrbitCocycle () (fun _ => 1) (fun x => unit_section 1 x) g () =
    wignerOrbitCocycle () (fun _ => Equiv.swap true false)
        (fun x => unit_section (Equiv.swap true false) x) g () *
      wignerSectionChange () (fun _ => 1) (fun _ => Equiv.swap true false)
        (fun x => unit_section 1 x) (fun x => unit_section (Equiv.swap true false) x) () :=
  wigner_section_change_cocycle () _ _ _ _ g ()

-- Known answer: the section change from `1` to `swap` is `swap`.
example : ((wignerSectionChange () (fun _ => 1) (fun _ => Equiv.swap true false)
    (fun x => unit_section 1 x) (fun x => unit_section (Equiv.swap true false) x) () :
      MulAction.stabilizer (Equiv.Perm Bool) ()) : Equiv.Perm Bool) =
    Equiv.swap true false := by
  change (Equiv.swap true false)⁻¹ * 1 = Equiv.swap true false
  rw [mul_one, Equiv.swap_inv]

-- Known answer: with the identity section the cocycle is the group element itself.
example (g : Equiv.Perm Bool) :
    ((wignerOrbitCocycle () (fun _ => 1) (fun x => unit_section 1 x) g () :
      MulAction.stabilizer (Equiv.Perm Bool) ()) : Equiv.Perm Bool) = g := by
  change (1 : Equiv.Perm Bool)⁻¹ * g * 1 = g
  group

example {G X : Type*} [Group G] [MulAction G X] (o : X) (s : X → G)
    (hs : ∀ x, s x • o = x) (g : G) (x : X) :
    wignerSectionChange o s s hs hs (g • x) * wignerOrbitCocycle o s hs g x =
      wignerOrbitCocycle o s hs g x * wignerSectionChange o s s hs hs x :=
  wigner_section_change_cocycle o s s hs hs g x

/-- A non-abelian orbit: `S₃` acting on `Fin 3` with base point `0`, sections
`s x = (0 x)` and `t x = (0 x)(1 2)`. -/
private abbrev σ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev sSec (x : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 0 x
private abbrev tSec (x : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 0 x * σ12

private theorem swapSection (x : Fin 3) : sSec x • (0 : Fin 3) = x := by
  simp [Equiv.Perm.smul_def]

private theorem twistedSection (x : Fin 3) : tSec x • (0 : Fin 3) = x := by
  rw [tSec, mul_smul, Equiv.Perm.smul_def σ12, show σ12 (0 : Fin 3) = 0 by decide]
  exact swapSection x

/-- Known answer: the section change `t⁻¹ s` is the stabilizer element `(1 2)` at `x = 2`. -/
example : ((wignerSectionChange (0 : Fin 3) sSec tSec swapSection twistedSection 2 :
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) : Equiv.Perm (Fin 3)) = σ12 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

/-- The coboundary identity for `g = (0 1)` at `x = 2` on the non-abelian orbit. -/
example : wignerSectionChange (0 : Fin 3) sSec tSec swapSection twistedSection (σ01 • (2 : Fin 3)) *
      wignerOrbitCocycle (0 : Fin 3) sSec swapSection σ01 2 =
    wignerOrbitCocycle (0 : Fin 3) tSec twistedSection σ01 2 *
      wignerSectionChange (0 : Fin 3) sSec tSec swapSection twistedSection 2 :=
  wigner_section_change_cocycle _ _ _ _ _ _ _

end Coelestis.QuantumFieldTheory
