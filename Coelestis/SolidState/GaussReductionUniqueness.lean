import Coelestis.SolidState.ReducedBasisMinima

/-!
# SS-08 · Lengths of a planar reduced basis are lattice invariants

Two linearly independent pairs in a real inner-product space that are integer combinations of each
other span the same lattice. If both are Lagrange-Gauss reduced, their first vectors have equal
length and their second vectors have equal length. If in addition the first vector is strictly
shorter than the second, the first vector is unique up to sign. The proof applies the
successive-minimum inequalities of `ReducedBasisMinima` in both directions.

The off-diagonal Gram entry (equal up to sign by the determinant), uniqueness of the second vector
and termination of the Gauss iteration are in the note.

Proof by GPT-6.2 Sol medium.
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
  have hCompare {u₁ u₂ v₁ v₂ : E} (hu : IsGaussReduced u₁ u₂) (hv : IsGaussReduced v₁ v₂)
      (hvInd : LinearIndependent ℝ ![v₁, v₂]) (hComb : IntegerCombinations u₁ u₂ v₁ v₂) :
      ‖u₁‖ ≤ ‖v₁‖ ∧ ‖u₂‖ ≤ ‖v₂‖ := by
    obtain ⟨m₁, n₁, m₂, n₂, hv₁, hv₂⟩ := hComb
    have hvNonzero : v₁ ≠ 0 := by simpa using hvInd.ne_zero (0 : Fin 2)
    have hPair : m₁ ≠ 0 ∨ n₁ ≠ 0 := by
      by_contra! h
      exact hvNonzero (by simp [hv₁, h.1, h.2])
    refine ⟨?_, ?_⟩
    · rw [hv₁]
      exact reduced_basis_first_minimum u₁ u₂ hu.1 hu.2 m₁ n₁ hPair
    · by_cases hn : n₂ = 0
      · have hn' : n₁ ≠ 0 := by
          intro h
          rw [hv₁, hv₂, LinearIndependent.pair_add_smul_add_smul_iff] at hvInd
          simpa [hn, h] using hvInd.2
        have hFirst : ‖u₂‖ ≤ ‖v₁‖ := by
          rw [hv₁]
          exact reduced_basis_second_minimum u₁ u₂ hu.1 hu.2 m₁ n₁ hn'
        exact hFirst.trans hv.1
      · rw [hv₂]
        exact reduced_basis_second_minimum u₁ u₂ hu.1 hu.2 m₂ n₂ hn
  have hForward := hCompare hb hc hcInd hbc
  have hBackward := hCompare hc hb hbInd hcb
  exact ⟨le_antisymm hForward.1 hBackward.1, le_antisymm hForward.2 hBackward.2⟩

/-- When the two lengths differ, the shorter reduced vector is unique up to sign. -/
theorem gauss_reduced_first_unique {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hc : IsGaussReduced c₁ c₂) (hStrict : ‖b₁‖ < ‖b₂‖)
    (hbInd : LinearIndependent ℝ ![b₁, b₂]) (hcInd : LinearIndependent ℝ ![c₁, c₂])
    (hbc : IntegerCombinations b₁ b₂ c₁ c₂) (hcb : IntegerCombinations c₁ c₂ b₁ b₂) :
    c₁ = b₁ ∨ c₁ = -b₁ := by
  have hLength := (gauss_reduced_lengths_unique hb hc hbInd hcInd hbc hcb).1
  obtain ⟨m, n, _, _, hc₁, _⟩ := hbc
  have hbNonzero : b₁ ≠ 0 := by simpa using hbInd.ne_zero (0 : Fin 2)
  have hn : n = 0 := by
    by_contra hn
    have hMin : ‖b₂‖ ≤ ‖c₁‖ := by
      rw [hc₁]
      exact reduced_basis_second_minimum b₁ b₂ hb.1 hb.2 m n hn
    rw [← hLength] at hMin
    exact (not_le_of_gt hStrict) hMin
  have hScale : c₁ = (m : ℝ) • b₁ := by simpa [hn] using hc₁
  have hAbs : |(m : ℝ)| = 1 := by
    rw [hScale, norm_smul, Real.norm_eq_abs] at hLength
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hbNonzero)) (by simpa using hLength.symm)
  by_cases hSign : 0 ≤ (m : ℝ)
  · left
    rw [abs_of_nonneg hSign] at hAbs
    rw [hScale, hAbs, one_smul]
  · right
    rw [abs_of_neg (lt_of_not_ge hSign)] at hAbs
    have hNeg : (m : ℝ) = -1 := by linarith
    rw [hScale, hNeg, neg_smul, one_smul]

end Coelestis.SolidState
