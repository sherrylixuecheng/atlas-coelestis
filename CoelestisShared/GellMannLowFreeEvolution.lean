import Mathlib

/-!
# Bounded free evolution for exponential switching

For a bounded operator on a complex Hilbert space, the free evolution is the
exponential of its imaginary multiple. The exponential addition and derivative
formulas apply, and self-adjointness gives a unitary evolution. These identities
are used in the incoming propagator and switched-state proofs (QF-91 and QF-92).
-/

namespace CoelestisShared.GellMannLowFreeEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable abbrev freeEvolution (H₀ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (Complex.I • H₀))

lemma freeEvolution_add (H₀ : E →L[ℂ] E) (a b : ℝ) :
    freeEvolution H₀ (a + b) = freeEvolution H₀ a * freeEvolution H₀ b := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold freeEvolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left a).smul_right b)

lemma freeEvolution_zero (H₀ : E →L[ℂ] E) : freeEvolution H₀ 0 = 1 := by
  simp [freeEvolution]

lemma freeEvolution_neg_mul (H₀ : E →L[ℂ] E) (a : ℝ) :
    freeEvolution H₀ (-a) * freeEvolution H₀ a = 1 := by
  rw [← freeEvolution_add, neg_add_cancel, freeEvolution_zero]

lemma freeEvolution_mul_neg (H₀ : E →L[ℂ] E) (a : ℝ) :
    freeEvolution H₀ a * freeEvolution H₀ (-a) = 1 := by
  rw [← freeEvolution_add, add_neg_cancel, freeEvolution_zero]

lemma freeEvolution_continuous (H₀ : E →L[ℂ] E) : Continuous (freeEvolution H₀) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma freeEvolution_hasDerivAt (H₀ : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (freeEvolution H₀) (freeEvolution H₀ t * (Complex.I • H₀)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H₀) t

lemma commute_freeEvolution (H₀ : E →L[ℂ] E) (t : ℝ) :
    Commute (Complex.I • H₀) (freeEvolution H₀ t) :=
  ((Commute.refl _).smul_right t).exp_right

lemma freeEvolution_mem_unitary (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    freeEvolution H₀ t ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, hH₀.star_eq]; simp

end CoelestisShared.GellMannLowFreeEvolution
