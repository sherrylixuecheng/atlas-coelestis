import Coelestis.MaterialsResponse.PiezoelectricNeumann

/-!
# Tests for Neumann's principle for the piezoelectric tensor

Witnesses that the hypotheses can hold, that the inversion is a real constraint on a
nonzero tensor, and known answers for the transformation law and the coefficient index.
-/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse

/-- Known answer: the identity transformation fixes a sample component of the all-ones tensor. -/
example : rotateRank3 1 (fun _ _ _ => 1) 0 1 2 = 1 := by
  simp [rotateRank3, Fin.sum_univ_three, Matrix.one_apply]

/-- Non-vacuity of the inversion hypothesis: the zero tensor satisfies it. -/
example : rotateRank3 (-1) (0 : Rank3Tensor) = 0 := by
  rw [rotateRank3_neg_one, neg_zero]

/-- The inversion hypothesis is not automatic: a nonzero tensor violates it. -/
example : rotateRank3 (-1) (fun _ _ _ => 1) ≠ (fun _ _ _ => 1) := by
  intro hInv
  have hZero := polar_rank3_eq_zero_of_inversion _ hInv
  have hComp := congrFun (congrFun (congrFun hZero 0) 0) 0
  norm_num at hComp

/-- Group-form witness: the two-element group `{1, −1}` with the zero tensor. -/
example : ∀ Q ∈ ({1, -1} : Set (Matrix (Fin 3) (Fin 3) ℝ)),
    rotateRank3 Q (0 : Rank3Tensor) = 0 := by
  intro Q _
  funext a b c
  simp [rotateRank3]

/-- A strain-symmetric nonzero tensor, with coefficient `d_ijk = i + j k`. -/
private def sampleStrainSymmetric : Rank3Tensor :=
  fun i j k => (i : ℝ) + (j : ℝ) * (k : ℝ)

/-- Non-vacuity of the strain-symmetry hypothesis. -/
example : ∀ i j k, sampleStrainSymmetric i j k = sampleStrainSymmetric i k j := by
  intro i j k
  simp only [sampleStrainSymmetric]
  ring

/-- The descent applies to the sample tensor. -/
example : ∃! a : Fin 3 × Sym2 (Fin 3) → ℝ,
    ∀ i j k, sampleStrainSymmetric i j k = a (piezoComponentIndex i j k) :=
  (piezo_strain_symmetry_iff_unique_coefficients _).1 fun i j k => by
    simp only [sampleStrainSymmetric]
    ring

/-- Known answers for the index: swapping the stress pair gives the same slot,
changing the polarization index does not. -/
example : piezoComponentIndex 0 1 2 = piezoComponentIndex 0 2 1 := by
  exact congrArg (Prod.mk 0) Sym2.eq_swap

example : piezoComponentIndex 0 1 2 ≠ piezoComponentIndex 1 1 2 := by
  simp [piezoComponentIndex]

/-- Known answer: there are six unordered stress index pairs. -/
example : Nat.card (Sym2 (Fin 3)) = 6 := by
  rw [Sym2.natCard, Nat.card_fin]
  decide

end CoelestisTest.MaterialsResponse
