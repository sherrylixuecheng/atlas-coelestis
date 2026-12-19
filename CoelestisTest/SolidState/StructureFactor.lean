import Coelestis.SolidState.StructureFactor

/-!
# Tests for SS-13 · Structure factor and systematic extinctions

1. **The hypotheses can hold together** (non-vacuity): `Even (1 + 1 + 0)` for the bcc
   even case, `Odd (1 + 0 + 0)` for the bcc odd case, and both an unmixed `(1,1,1)` and a
   mixed `(1,0,0)` index triple for fcc.
2. **Known answers**: bcc `(100)` is extinct and `(110)` has `F = 2`; fcc `(111)` and `(200)`
   have `F = 4`, `(100)` and `(110)` are extinct; the simple cubic cell gives `F = 1`; and the
   `(000)` reflection counts the atoms of each cell (2 for bcc, 4 for fcc).
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState

/-- Non-vacuity: an unmixed and a mixed fcc index triple exist. -/
example : Unmixed 1 1 1 ∧ ¬ Unmixed 1 0 0 := by
  refine ⟨Or.inr ⟨odd_one, odd_one, odd_one⟩, ?_⟩
  rintro (⟨h, -, -⟩ | ⟨-, h, -⟩)
  · exact (Int.not_even_one) h
  · exact (Int.not_odd_zero) h

/-- bcc `(100)` is extinct. -/
example : structureFactor bccBasis 1 0 0 = 0 :=
  bcc_structureFactor_of_odd 1 0 0 (by decide)

/-- bcc `(110)` has `F = 2`. -/
example : structureFactor bccBasis 1 1 0 = 2 :=
  bcc_structureFactor_of_even 1 1 0 (by decide)

/-- bcc `(000)` counts the two atoms of the cell. -/
example : structureFactor bccBasis 0 0 0 = 2 := by
  rw [bcc_structureFactor]; norm_num

/-- fcc `(111)` has `F = 4`. -/
example : structureFactor fccBasis 1 1 1 = 4 :=
  fcc_structureFactor_of_unmixed 1 1 1 (Or.inr ⟨odd_one, odd_one, odd_one⟩)

/-- fcc `(200)` has `F = 4`. -/
example : structureFactor fccBasis 2 0 0 = 4 :=
  fcc_structureFactor_of_unmixed 2 0 0 (Or.inl ⟨even_two, Even.zero, Even.zero⟩)

/-- fcc `(100)` is extinct, read off the explicit sign formula. -/
example : structureFactor fccBasis 1 0 0 = 0 := by
  rw [fcc_structureFactor]; norm_num

/-- fcc `(110)` is extinct. -/
example : structureFactor fccBasis 1 1 0 = 0 := by
  rw [fcc_structureFactor]; norm_num

/-- fcc `(000)` counts the four atoms of the cell. -/
example : structureFactor fccBasis 0 0 0 = 4 := by
  rw [fcc_structureFactor]; norm_num

/-- Simple cubic: `F = 1` for `(123)`. -/
example : structureFactor (fun _ : Fin 1 => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) 1 2 3 = 1 :=
  structureFactor_sc 1 2 3

/-- Translating the bcc basis by the lattice vector `(1, 0, -2)` does not change `F(110)`. -/
example : structureFactor (fun j => ((bccBasis j).1 + (1 : ℤ), (bccBasis j).2.1 + (0 : ℤ),
    (bccBasis j).2.2 + (-2 : ℤ))) 1 1 0 = 2 := by
  rw [structureFactor_translate]; exact bcc_structureFactor_of_even 1 1 0 (by decide)

end Coelestis.SolidState.Test
