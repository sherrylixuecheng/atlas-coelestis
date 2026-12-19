import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.ConjFinite

/-!
# SY-21 · Existence and completeness of the complex character table (statement)

For a finite group `G`, there exists a finite family of finite-dimensional irreducible complex
representations with exactly one representative of each isomorphism class. Completeness
quantifies over representation spaces in the universe of `G`. For this family, the character of
the regular representation is the sum of its irreducible characters weighted by their degrees,
the squares of the degrees sum to the group order, the number of irreducibles equals the
number of conjugacy classes, and the column pairing is the centralizer order for conjugate
elements and zero otherwise. Every class function expands in the same irreducible characters,
with each coefficient given by a conjugate-character pairing weighted by centralizer orders.

The statement concerns finite groups over the complex numbers. It asserts existence of the
family and the table identities without providing a computational procedure for the entries.
-/
namespace Coelestis.Symmetry

open Module Representation

universe u

/-- A finite-dimensional irreducible complex representation on a space in the universe of `G`. -/
structure IrreducibleComplexRep (G : Type u) [Group G] where
  space : Type u
  [addCommGroup : AddCommGroup space]
  [complexModule : Module ℂ space]
  [finiteDimensional : FiniteDimensional ℂ space]
  ρ : Representation ℂ G space
  [irreducible : ρ.IsIrreducible]

attribute [instance] IrreducibleComplexRep.addCommGroup IrreducibleComplexRep.complexModule
  IrreducibleComplexRep.finiteDimensional IrreducibleComplexRep.irreducible

variable {G : Type u} [Group G] [Fintype G]

/-- Every finite group has a finite family of pairwise non-isomorphic irreducible complex
representations containing one representative of each isomorphism class. -/
theorem exists_complete_character_family :
    ∃ (ι : Type u) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep G),
      (∀ i j, Nonempty ((σ i).ρ.Equiv (σ j).ρ) → i = j) ∧
      (∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i).ρ)) := by
  sorry

open scoped Classical in
/-- Every finite group has a complete complex character table. The finite family has
one irreducible per isomorphism class and satisfies the regular-character identity,
the sum of squares of degrees, the conjugacy-class count, and column orthogonality.
Every class function expands in the same irreducible characters. -/
theorem exists_complete_character_table :
    ∃ (ι : Type u) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep G),
      (∀ i j, Nonempty ((σ i).ρ.Equiv (σ j).ρ) → i = j) ∧
      (∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i).ρ)) ∧
      (∀ g : G, ∑ i, (finrank ℂ (σ i).space : ℂ) * (σ i).ρ.character g =
        if g = 1 then (Fintype.card G : ℂ) else 0) ∧
      (∑ i, finrank ℂ (σ i).space ^ 2 = Fintype.card G) ∧
      (Fintype.card ι = Nat.card (ConjClasses G)) ∧
      (∀ g h : G, ∑ i, (σ i).ρ.character g * starRingEnd ℂ ((σ i).ρ.character h) =
        ((if IsConj g h then Nat.card (Subgroup.centralizer {g}) else 0 : ℕ) : ℂ)) ∧
      (∀ (r : ConjClasses G → G) (_ : ∀ c, ConjClasses.mk (r c) = c)
        (f : ConjClasses G → ℂ) (c' : ConjClasses G),
        ∑ i, (∑ c : ConjClasses G,
            (f c / (Nat.card (Subgroup.centralizer {r c}) : ℂ)) *
              starRingEnd ℂ ((σ i).ρ.character (r c))) * (σ i).ρ.character (r c') = f c') := by
  sorry

end Coelestis.Symmetry
