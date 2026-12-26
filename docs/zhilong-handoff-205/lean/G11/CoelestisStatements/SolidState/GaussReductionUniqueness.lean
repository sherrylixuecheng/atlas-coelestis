import CoelestisStatements.SolidState.ReducedBasisMinima

/-!
# SS-08 · Lengths of a planar reduced basis are lattice invariants

Two linearly independent pairs in a real inner-product space that are integer combinations of each
other span the same lattice. If both are Lagrange-Gauss reduced, their first vectors have equal
length and their second vectors have equal length. If in addition the first vector is strictly
shorter than the second, the first vector is unique up to sign. The proof applies the
successive-minimum inequalities of `ReducedBasisMinima` in both directions.

The off-diagonal Gram entry (equal up to sign by the determinant), uniqueness of the second vector
and termination of the Gauss iteration are in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lagrange-Gauss reduction inequalities. -/
def IsGaussReduced (b₁ b₂ : E) : Prop :=
  ‖b₁‖ ≤ ‖b₂‖ ∧ 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2

/-- The second pair consists of integer combinations of the first. -/
def IntegerCombinations (b₁ b₂ c₁ c₂ : E) : Prop :=
  ∃ m₁ n₁ m₂ n₂ : ℤ, c₁ = (m₁ : ℝ) • b₁ + (n₁ : ℝ) • b₂ ∧ c₂ = (m₂ : ℝ) • b₁ + (n₂ : ℝ) • b₂

/-- Reduced bases of the same planar lattice have the same pair of lengths. -/
theorem gauss_reduced_lengths_unique {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hc : IsGaussReduced c₁ c₂) (hbInd : LinearIndependent ℝ ![b₁, b₂])
    (hcInd : LinearIndependent ℝ ![c₁, c₂]) (hbc : IntegerCombinations b₁ b₂ c₁ c₂)
    (hcb : IntegerCombinations c₁ c₂ b₁ b₂) : ‖b₁‖ = ‖c₁‖ ∧ ‖b₂‖ = ‖c₂‖ := by
  sorry

/-- When the two lengths differ, the shorter reduced vector is unique up to sign. -/
theorem gauss_reduced_first_unique {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hc : IsGaussReduced c₁ c₂) (hStrict : ‖b₁‖ < ‖b₂‖)
    (hbInd : LinearIndependent ℝ ![b₁, b₂]) (hcInd : LinearIndependent ℝ ![c₁, c₂])
    (hbc : IntegerCombinations b₁ b₂ c₁ c₂) (hcb : IntegerCombinations c₁ c₂ b₁ b₂) :
    c₁ = b₁ ∨ c₁ = -b₁ := by
  sorry

end Coelestis.SolidState
