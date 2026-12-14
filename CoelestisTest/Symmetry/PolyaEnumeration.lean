import Coelestis.Symmetry.PolyaEnumeration
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic

/-!
# Tests for SY-08 · Pólya enumeration of isomers

The benzene ring: the dihedral group D6 (`DihedralGroup 6`, order 12) acting on the six ring
positions `ZMod 6`, rotations `r i : x ↦ i + x` and reflections `sr i : x ↦ -i - x`.

1. **The hypotheses can hold together** (the statement is not vacuous): this is a finite group acting
   on a finite set of sites (the instance below).
2. **Known answer, cycle counts**: from the fixed-colouring count (SY-08.1) and a direct count of the
   two-colourings fixed by each element, the cycle numbers are the textbook ones: identity 6, the
   rotations by ±60° 1, by ±120° 2, by 180° 3; reflections through two opposite atoms 4, through two
   opposite bond midpoints 3.
3. **Known answer, isomer count**: Pólya's formula (SY-08.2) gives
   (64 + 2·2 + 2·4 + 8 + 3·16 + 3·8) / 12 = 156 / 12 = 13 hydrogen/chlorine patterns on benzene
   (benzene, 1 mono-, 3 di-, 3 tri-, 3 tetra-, 1 penta-chloro, hexachlorobenzene).
   The listed counts by composition are background, not separately proved in this test.
-/

namespace Coelestis.Symmetry.Test

open MulAction DihedralGroup Coelestis.Symmetry

attribute [local instance] arrowAction

/-- D6 on the six positions of the benzene ring. -/
def ringAct : DihedralGroup 6 → ZMod 6 → ZMod 6
  | r i, x => i + x
  | sr i, x => -i - x

instance : MulAction (DihedralGroup 6) (ZMod 6) where
  smul := ringAct
  one_smul x := by show (0 : ZMod 6) + x = x; simp
  mul_smul g h x := by
    show ringAct (g * h) x = ringAct g (ringAct h x)
    cases g <;> cases h <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, ringAct] <;> ring

/-- Test 1: the hypotheses of `polya_enumeration` are satisfiable (a finite group acting on a finite
set of sites). -/
example : Nonempty (MulAction (DihedralGroup 6) (ZMod 6)) ∧ Nonempty (Fintype (DihedralGroup 6)) ∧
    Finite (ZMod 6) ∧ Nat.card (ZMod 6) = 6 :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, by simp⟩

/-- Expected cycle numbers of the twelve elements of D6 on the ring positions. -/
def cyc : DihedralGroup 6 → ℕ
  | r i => [6, 1, 2, 3, 2, 1].getD i.val 0
  | sr i => [4, 3, 4, 3, 4, 3].getD i.val 0

/-- Test 2: the cycle numbers of D6 on benzene. -/
theorem numCycles_D6 (g : DihedralGroup 6) : numCycles (ZMod 6) g = cyc g := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only
  rw [← card_fixedBy_colourings, Nat.card_eq_fintype_card]
  revert g
  decide

/-- Test 3: there are 13 H/Cl substitution patterns C6H(6-m)Cl(m), m = 0..6, including benzene. -/
theorem chlorobenzenes : Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 2)) = 13 := by
  have h := polya_enumeration (G := DihedralGroup 6) (X := ZMod 6) 2
  simp only [numCycles_D6] at h
  have hs : (∑ g : DihedralGroup 6, ((2 : ℕ) : ℚ) ^ cyc g) =
      ((∑ g : DihedralGroup 6, 2 ^ cyc g : ℕ) : ℚ) := by
    push_cast; rfl
  have hn : (∑ g : DihedralGroup 6, 2 ^ cyc g : ℕ) = 156 := by decide
  rw [hs, hn, DihedralGroup.card] at h
  exact_mod_cast (by rw [h]; norm_num :
    (Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 2)) : ℚ) = 13)

end Coelestis.Symmetry.Test
