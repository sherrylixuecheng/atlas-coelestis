import Coelestis.Symmetry.PolyaEnumeration

/-!
# Tests for SY-08 · Pólya enumeration of isomers

The benzene ring: the dihedral group D6 (`DihedralGroup 6`, order 12) acting on the six ring
positions `ZMod 6`, rotations `r i : x ↦ i + x` and reflections `sr i : x ↦ -i - x`.

1. **The hypotheses can hold together**: `card_fixedBy_colourings` applied to the ring action and
   the unit rotation, together with the decided count of its fixed colourings, gives the cycle
   number `c(r 1) = 1` (one six-cycle).
2. **Known answers**: the identity fixes all 64 colourings and the unit
   rotation fixes the two constant colourings. The full action has 13 orbits.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry.Test

open MulAction DihedralGroup Coelestis.Symmetry

attribute [local instance] arrowAction

/-- Test 1: `card_fixedBy_colourings` on the benzene ring gives one cycle for the unit rotation. -/
example : numCycles (ZMod 6) (r 1 : DihedralGroup 6) = 1 := by
  have hfix : Nat.card (fixedBy (ZMod 6 → Fin 2) (r 1 : DihedralGroup 6)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have h := card_fixedBy_colourings (X := ZMod 6) 2 (r 1 : DihedralGroup 6)
  rw [hfix] at h
  apply Nat.pow_right_injective (le_refl 2)
  change 2 ^ numCycles (ZMod 6) (r 1 : DihedralGroup 6) = 2 ^ 1
  rw [pow_one]
  exact h.symm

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
