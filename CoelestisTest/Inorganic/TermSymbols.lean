import Coelestis.Inorganic.TermSymbols

/-!
# Tests for IC-01 · Russell–Saunders terms and Hund's rules

1. **The hypotheses can hold** (the ground-level theorems are not vacuous): the term list
   `{¹S, ¹D, ³P}` does reproduce the `p²` table, and likewise for `p³`, `p⁴`, `d²`.
2. **Known answers** for the `p²` microstate table: 15 microstates; `(M_L, M_S) = (0, 0)` occurs
   3 times, `(2, 0)` once, `(1, 1)` once, `(2, 1)` never (it would need two α electrons in
   `m_l = 1`); the `³P` box has 9 entries; the term-extraction count of the table gives `³P` once
   and `³D` zero times.
3. **A wrong decomposition is rejected**: `{¹P, ³D}` does not give the `p²` table.
4. **Hund's selection on a toy list** and the `J` rule on both sides of half filling.
-/

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic

/-- Test 1: the term lists satisfy the hypotheses of the ground-level theorems. -/
example : termBoxSum {(0, 0), (2, 0), (1, 2)} = microstateTable 1 2 := p2_terms.symm
example : termBoxSum {(0, 3), (2, 1), (1, 1)} = microstateTable 1 3 := p3_terms.symm
example : termBoxSum {(0, 0), (2, 0), (1, 2)} = microstateTable 1 4 := p4_terms.symm
example : termBoxSum {(0, 0), (2, 0), (4, 0), (1, 2), (3, 2)} = microstateTable 2 2 :=
  d2_terms.symm

/-- Test 2: known entries of the `p²` table and of the `³P` box. -/
example : (microstates 1 2).card = 15 := by decide
example : (microstateTable 1 2).count (0, 0) = 3 := by decide +kernel
example : (microstateTable 1 2).count (2, 0) = 1 := by decide +kernel
example : (microstateTable 1 2).count (1, 2) = 1 := by decide +kernel
example : (microstateTable 1 2).count (2, 2) = 0 := by decide +kernel
example : Multiset.card (termBox (1, 2)) = 9 := by decide +kernel
example : termCount (microstateTable 1 2) (1, 2) = 1 := by decide +kernel
example : termCount (microstateTable 1 2) (2, 2) = 0 := by decide +kernel

/-- Test 3: `¹P + ³D` (3 + 15 = 18 states) is not a decomposition of `p²`. -/
example : termBoxSum {(1, 0), (2, 2)} ≠ microstateTable 1 2 := by
  rw [Ne, p2_terms_unique]; decide

/-- Test 4: Hund's selection picks the highest spin first, then the highest `L`. -/
example : IsHundGround {(4, 0), (1, 2), (3, 2)} (3, 2) := by decide
example : ¬ IsHundGround {(4, 0), (1, 2), (3, 2)} (4, 0) := by decide
example : hundTwoJ 1 2 (1, 2) = 0 ∧ hundTwoJ 1 4 (1, 2) = 4 := by decide

end Coelestis.Inorganic.Test
