import Coelestis.Symmetry.CharacterFamilyExistence
import CoelestisTest.Symmetry.IsotypicProjector

/-!
# Tests for SY-21 · Existence and completeness of the complex character table

The existence statement supplies both a finite family and a representative for the
trivial irreducible, with no completeness input. For the trivial group the table
has one row and the sum of squared degrees is one.
-/
namespace Coelestis.Symmetry.Test.CharacterFamilyExistence

open Module Representation

example :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep Unit) (i : ι),
      Nonempty ((trivial ℂ Unit ℂ).Equiv (σ i).ρ) := by
  obtain ⟨ι, hι, σ, _, hComplete⟩ := exists_complete_character_family (G := Unit)
  obtain ⟨i, hi⟩ := hComplete ℂ (trivial ℂ Unit ℂ) inferInstance
  exact ⟨ι, hι, σ, i, hi⟩

example :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep Unit),
      Fintype.card ι = 1 ∧ ∑ i, finrank ℂ (σ i).space ^ 2 = 1 := by
  obtain ⟨ι, hι, σ, _, _, _, hDegrees, hRows, _, _⟩ :=
    exists_complete_character_table (G := Unit)
  have hClasses : Nat.card (ConjClasses Unit) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨ConjClasses.mk (), ?_⟩
    intro c
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep c
    cases g
    exact hg.symm
  refine ⟨ι, hι, σ, hRows.trans hClasses, ?_⟩
  simpa using hDegrees

end Coelestis.Symmetry.Test.CharacterFamilyExistence
