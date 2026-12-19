import Coelestis.Symmetry.PolyaEnumeration

/-!
# Tests for SY-08 · Pólya enumeration of isomers

The benzene ring: the dihedral group D6 (`DihedralGroup 6`, order 12) acting on the six ring
positions `ZMod 6`, rotations `r i : x ↦ i + x` and reflections `sr i : x ↦ -i - x`.

1. **The hypotheses can hold together** (the statement is not vacuous): this is a finite group acting
   on a finite set of sites (the ring action in production).
2. **Known answers**: the identity fixes all 64 colourings and the unit
   rotation fixes the two constant colourings. The full action has 13 orbits.
-/

namespace Coelestis.Symmetry.Test

open MulAction DihedralGroup Coelestis.Symmetry

attribute [local instance] arrowAction

/-- Test 1: the hypotheses of `polya_enumeration` are satisfiable (a finite group acting on a finite
set of sites). -/
example : Nonempty (MulAction (DihedralGroup 6) (ZMod 6)) ∧ Nonempty (Fintype (DihedralGroup 6)) ∧
    Finite (ZMod 6) ∧ Nat.card (ZMod 6) = 6 :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, by simp⟩

/-- The identity fixes every binary colouring, whereas a unit rotation fixes only the two
constant colourings. -/
example : Nat.card (fixedBy (ZMod 6 → Fin 2) (r 0 : DihedralGroup 6)) = 64 := by
  rw [Nat.card_eq_fintype_card]
  decide

example : Nat.card (fixedBy (ZMod 6 → Fin 2) (r 1 : DihedralGroup 6)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Regression for the two-colour orbit count. -/
example : Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 2)) = 13 :=
  chlorobenzenes

end Coelestis.Symmetry.Test
