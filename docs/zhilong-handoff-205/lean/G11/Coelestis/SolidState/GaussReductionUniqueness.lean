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

private lemma first_le {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hInt : IntegerCombinations b₁ b₂ c₁ c₂) (hInd : LinearIndependent ℝ ![c₁, c₂]) :
    ‖b₁‖ ≤ ‖c₁‖ := by
  obtain ⟨m₁, n₁, -, -, h₁, -⟩ := hInt
  have hNe : c₁ ≠ 0 := by simpa using hInd.ne_zero 0
  have hPair : m₁ ≠ 0 ∨ n₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hNe (by rw [h₁, h.1, h.2]; simp)
  rw [h₁]
  exact reduced_basis_first_minimum b₁ b₂ hb.1 hb.2 m₁ n₁ hPair

private lemma second_le {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂) (hc : ‖c₁‖ ≤ ‖c₂‖)
    (hInt : IntegerCombinations b₁ b₂ c₁ c₂) (hInd : LinearIndependent ℝ ![c₁, c₂]) :
    ‖b₂‖ ≤ ‖c₂‖ := by
  obtain ⟨m₁, n₁, m₂, n₂, h₁, h₂⟩ := hInt
  by_cases hn₂ : n₂ = 0
  · have hn₁ : n₁ ≠ 0 := by
      intro hn₁
      rw [LinearIndependent.pair_iff] at hInd
      have hRel : (m₂ : ℝ) • c₁ + (-(m₁ : ℝ)) • c₂ = 0 := by
        rw [h₁, h₂, hn₁, hn₂]
        simp only [Int.cast_zero, zero_smul, add_zero, smul_smul, neg_mul, neg_smul]
        rw [mul_comm, add_neg_cancel]
      obtain ⟨hm₂, -⟩ := hInd _ _ hRel
      have hZero : c₂ = 0 := by rw [h₂, hn₂, hm₂]; simp
      have hOne := (hInd 0 1 (by rw [hZero]; simp)).2
      exact one_ne_zero hOne
    calc ‖b₂‖ ≤ ‖c₁‖ := by
          rw [h₁]
          exact reduced_basis_second_minimum b₁ b₂ hb.1 hb.2 m₁ n₁ hn₁
      _ ≤ ‖c₂‖ := hc
  · rw [h₂]
    exact reduced_basis_second_minimum b₁ b₂ hb.1 hb.2 m₂ n₂ hn₂

/-- Reduced bases of the same planar lattice have the same pair of lengths. -/
theorem gauss_reduced_lengths_unique {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hc : IsGaussReduced c₁ c₂) (hbInd : LinearIndependent ℝ ![b₁, b₂])
    (hcInd : LinearIndependent ℝ ![c₁, c₂]) (hbc : IntegerCombinations b₁ b₂ c₁ c₂)
    (hcb : IntegerCombinations c₁ c₂ b₁ b₂) : ‖b₁‖ = ‖c₁‖ ∧ ‖b₂‖ = ‖c₂‖ :=
  ⟨le_antisymm (first_le hb hbc hcInd) (first_le hc hcb hbInd),
    le_antisymm (second_le hb hc.1 hbc hcInd) (second_le hc hb.1 hcb hbInd)⟩

/-- When the two lengths differ, the shorter reduced vector is unique up to sign. -/
theorem gauss_reduced_first_unique {b₁ b₂ c₁ c₂ : E} (hb : IsGaussReduced b₁ b₂)
    (hc : IsGaussReduced c₁ c₂) (hStrict : ‖b₁‖ < ‖b₂‖)
    (hbInd : LinearIndependent ℝ ![b₁, b₂]) (hcInd : LinearIndependent ℝ ![c₁, c₂])
    (hbc : IntegerCombinations b₁ b₂ c₁ c₂) (hcb : IntegerCombinations c₁ c₂ b₁ b₂) :
    c₁ = b₁ ∨ c₁ = -b₁ := by
  have hLength := (gauss_reduced_lengths_unique hb hc hbInd hcInd hbc hcb).1
  obtain ⟨m₁, n₁, -, -, h₁, -⟩ := hbc
  have hn : n₁ = 0 := by
    by_contra hn
    have h := reduced_basis_second_minimum b₁ b₂ hb.1 hb.2 m₁ n₁ hn
    rw [← h₁, ← hLength] at h
    exact absurd hStrict (not_lt.mpr h)
  have hMul : c₁ = (m₁ : ℝ) • b₁ := by rw [h₁, hn]; simp
  have hb₁ : ‖b₁‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hbInd.ne_zero 0)
  have hAbs : |(m₁ : ℝ)| = 1 := by
    have h : |(m₁ : ℝ)| * ‖b₁‖ = 1 * ‖b₁‖ := by
      rw [one_mul, ← Real.norm_eq_abs, ← norm_smul, ← hMul, hLength]
    exact mul_right_cancel₀ hb₁ h
  rcases (abs_eq zero_le_one).mp hAbs with h | h
  · left; rw [hMul, h, one_smul]
  · right; rw [hMul, h, neg_one_smul]

end Coelestis.SolidState
