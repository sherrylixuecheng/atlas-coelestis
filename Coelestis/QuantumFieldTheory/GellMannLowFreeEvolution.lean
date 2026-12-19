import Mathlib

/-!
# Bounded free evolution for exponential switching

For a bounded operator on a complex Hilbert space, the free evolution is the
exponential of its imaginary multiple. The exponential addition and derivative
formulas apply, and self-adjointness gives a unitary evolution. These identities
are used in the incoming propagator and switched-state proofs (QF-143 and QF-144).
-/

namespace Coelestis.QuantumFieldTheory.GellMannLowFreeEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable abbrev evolution (H₀ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (Complex.I • H₀))

lemma evolution_add (H₀ : E →L[ℂ] E) (a b : ℝ) :
    evolution H₀ (a + b) = evolution H₀ a * evolution H₀ b := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold evolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left a).smul_right b)

lemma evolution_zero (H₀ : E →L[ℂ] E) : evolution H₀ 0 = 1 := by
  simp [evolution]

lemma evolution_neg_mul (H₀ : E →L[ℂ] E) (a : ℝ) :
    evolution H₀ (-a) * evolution H₀ a = 1 := by
  rw [← evolution_add, neg_add_cancel, evolution_zero]

lemma evolution_continuous (H₀ : E →L[ℂ] E) : Continuous (evolution H₀) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma evolution_hasDerivAt (H₀ : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (evolution H₀) (evolution H₀ t * (Complex.I • H₀)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H₀) t

lemma commute_evolution (H₀ : E →L[ℂ] E) (t : ℝ) :
    Commute (Complex.I • H₀) (evolution H₀ t) :=
  ((Commute.refl _).smul_right t).exp_right

lemma evolution_mem_unitary (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    evolution H₀ t ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, hH₀.star_eq]; simp

end Coelestis.QuantumFieldTheory.GellMannLowFreeEvolution
