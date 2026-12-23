import Coelestis.AMOPhysics.OpticalEquivalence

/-!
# Tests for AM-13 · Optical equivalence theorem and `g⁽²⁾(0) ≥ 1`

1. **The hypotheses can hold together**: the point mass `P = δ_α`, `α ≠ 0`, is a probability
   measure with finite `∫|α|⁴ dP` and non-zero mean photon number, so `one_le_g2_pRepProb`
   applies; it describes the coherent state `|α⟩` (`pRepProb δ_α = photonProb α`).
2. **Known answer, coherent light**: `g⁽²⁾(0) = 1` for `α = 1`, both from `g2_coherentState`
   and from the P-function formula `g2_pRepProb` with `P = δ₁`.
3. **Known answer, bunched light**: the equal mixture of the vacuum and `|α = 1⟩`
   (`P = ½δ₀ + ½δ₁`) has `∫|α|⁴ dP = ∫|α|² dP = ½`, hence `g⁽²⁾(0) = 2`.
4. **Known answer, Fock states**: `g⁽²⁾(0) = 0` for `|1⟩` and `½` for `|2⟩`.
5. **The vacuum is classical** (why `n ≥ 1` is needed in `fockState_no_classical_P`): the
   photon-number distribution of `|0⟩` is that of `P = δ₀`.
-/

namespace Coelestis.AMOPhysics.Test

open MeasureTheory

/-- A point mass reproduces the coherent-state photon statistics. -/
private lemma pRepProb_dirac (α : ℂ) (n : ℕ) : pRepProb (Measure.dirac α) n = photonProb α n := by
  simp [pRepProb]

/-- Test 1: all hypotheses of `one_le_g2_pRepProb` hold for `P = δ_α`, `α ≠ 0`. -/
example (α : ℂ) (hα : α ≠ 0) :
    IsProbabilityMeasure (Measure.dirac α) ∧
      Integrable (fun β : ℂ => ‖β‖ ^ 4) (Measure.dirac α) ∧
      ∫ β, ‖β‖ ^ 2 ∂(Measure.dirac α) ≠ 0 := by
  refine ⟨inferInstance, integrable_dirac eNorm_lt_top, ?_⟩
  simp [hα]

/-- Test 1 (continued): applying the theorem to the witness. -/
example (α : ℂ) (hα : α ≠ 0) : 1 ≤ g2 (pRepProb (Measure.dirac α)) :=
  one_le_g2_pRepProb _ (integrable_dirac eNorm_lt_top) (by simp [hα])

/-- Test 2: `g⁽²⁾(0) = 1` for `|α = 1⟩`, from `g2_coherentState` and from `g2_pRepProb`. -/
example : g2 (photonProb 1) = 1 ∧ g2 (pRepProb (Measure.dirac (1 : ℂ))) = 1 := by
  refine ⟨g2_coherentState 1 one_ne_zero, ?_⟩
  rw [g2_pRepProb _ (integrable_dirac eNorm_lt_top)]
  simp

/-- The equal mixture of the vacuum and the coherent state `|1⟩`. -/
private noncomputable def halfMix : Measure ℂ :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1

private instance : IsProbabilityMeasure halfMix := by
  constructor
  simp only [halfMix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Test 3: the vacuum/coherent mixture is bunched, `g⁽²⁾(0) = 2`. -/
example : g2 (pRepProb halfMix) = 2 := by
  have hI : ∀ k : ℕ, Integrable (fun β : ℂ => ‖β‖ ^ k) halfMix := fun k =>
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
  have hJ : ∀ k : ℕ, 1 ≤ k → ∫ β, ‖β‖ ^ k ∂halfMix = 1 / 2 := by
    intro k hk
    rw [halfMix, integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  rw [g2_pRepProb _ (hI 4), hJ 4 (by norm_num), hJ 2 (by norm_num)]
  norm_num

/-- Test 4: `g⁽²⁾(0) = 0` for `|1⟩` and `1/2` for `|2⟩`. -/
example : g2 (numberDist (fockState 1)) = 0 ∧ g2 (numberDist (fockState 2)) = 1 / 2 := by
  rw [g2_fockState 1 le_rfl, g2_fockState 2 (by norm_num)]
  norm_num

/-- Test 5: the vacuum `|0⟩` has the photon statistics of `P = δ₀`, so it is classical. -/
example (m : ℕ) : pRepProb (Measure.dirac 0) m = numberDist (fockState 0) m := by
  rw [pRepProb_dirac, photonProb_eq_poisson]
  unfold numberDist fockState
  rw [BosonicLean.Fock.FormalFock.coeff_single]
  rcases m with _ | m
  · simp
  · simp

end Coelestis.AMOPhysics.Test
