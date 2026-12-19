import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Limit.SourceApproximation.ApproximationBudget

/-! # Source norm and the retained internal coefficient carrier
The sign convention for velocity moments has unit modulus. This module pins the exact source
energy before any real-valued norm is used, including finiteness and the finite index set.
-/

namespace LandauDamping.IndepMV
open CylinderFourier FieldTrace MeasureTheory MultiIndex
noncomputable section
variable {d : ℕ}

theorem gevWeight_eq_sobolevGevreyWeight (lam s : ℝ) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    gevWeight lam s k eta = sobolevGevreyWeight 0 lam s k eta := by
  simp only [gevWeight, bracket, mixedBracket, freqSq, latticeNorm_sq,
    sobolevGevreyWeight, Real.rpow_zero, one_mul]

/-- Equality of the extended-real energies in the independent and internal conventions. -/
theorem weightedCoeffSq_eq_sourceEnergy {b : MixedCoeffField d d}
    (hb : AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d)) (lam s : ℝ) :
    weightedCoeffSq (sobolevGevreyWeight 0 lam s) (mixedCoeffUncurry b) =
      ∫⁻ p, ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2)
        ∂(Measure.count.prod volume) := by
  have hw : Measurable (fun p : CoeffIndex d d => gevWeight lam s p.1 p.2) := by
    simp_rw [gevWeight_eq_sobolevGevreyWeight]
    exact measurable_weight_uncurry (measurable_sobolevGevreyWeight 0 lam s)
  have hm := (((hw.aestronglyMeasurable.mul hb.norm).pow 2).aemeasurable).ennreal_ofReal
  have he := lintegral_coeffMeasure_eq_tsum_lintegral hm
  change (∫⁻ p, ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2)
      ∂coeffMeasure d d) = ∑' k, ∫⁻ eta,
        ENNReal.ofReal ((gevWeight lam s k eta * ‖b k eta‖) ^ 2) at he
  rw [show (Measure.count.prod volume : Measure (CoeffIndex d d)) = coeffMeasure d d from rfl,
    he, weightedCoeffSq]
  apply tsum_congr
  intro k
  apply lintegral_congr
  intro eta
  rw [gevWeight_eq_sobolevGevreyWeight, ENNReal.ofReal_pow
    (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)),
    ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _), ofReal_norm_eq_enorm,
    mul_pow]
  rfl

/-- Source signs and zero extension require no assumptions beyond the retained moment range. -/
def signedRetainedSource (m : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  if alpha ∈ multiIdx d m then fun k eta => (-1 : ℂ) ^ (∑ i, alpha i) * a alpha k eta
  else 0

theorem signedRetainedSource_apply {m : ℕ} (a : (Fin d → ℕ) → MixedCoeffField d d)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIdx d m) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    signedRetainedSource m a alpha k eta = (-1 : ℂ) ^ (∑ i, alpha i) * a alpha k eta := by
  classical
  simp only [signedRetainedSource, if_pos ha]

theorem norm_signedRetainedSource {m : ℕ} (a : (Fin d → ℕ) → MixedCoeffField d d)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIdx d m) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖signedRetainedSource m a alpha k eta‖ = ‖a alpha k eta‖ := by
  rw [signedRetainedSource_apply a ha]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem SourceDatum.aestronglyMeasurable_signedRetainedSource
    {m : ℕ} {lam s : ℝ} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d} (D : SourceDatum m lam s u a)
    (alpha : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (signedRetainedSource m a alpha))
      (coeffMeasure d d) := by
  classical
  by_cases ha : alpha ∈ multiIdx d m
  · exact ((D.finite alpha ha).1.const_mul ((-1 : ℂ) ^ (∑ i, alpha i))).congr
      (Filter.Eventually.of_forall fun p => by
        simp only [signedRetainedSource, if_pos ha]
        rfl)
  · simp only [signedRetainedSource, if_neg ha]
    exact aestronglyMeasurable_const

/-- Unit-modulus source signs leave every weighted energy unchanged on the retained range. -/
theorem weightedCoeffSq_signedRetainedSource {m : ℕ}
    (a : (Fin d → ℕ) → MixedCoeffField d d) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIdx d m) (W : MixedWeight d d) :
    weightedCoeffSq W (mixedCoeffUncurry (signedRetainedSource m a alpha)) =
      weightedCoeffSq W (mixedCoeffUncurry (a alpha)) := by
  simp only [weightedCoeffSq, ← ofReal_norm_eq_enorm, mixedCoeffUncurry_apply,
    norm_signedRetainedSource a ha]

theorem SourceDatum.weightedCoeffSq_signedRetainedSource_ne_top
    {m : ℕ} {lam s : ℝ} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d} (D : SourceDatum m lam s u a)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIdx d m) :
    weightedCoeffSq (sobolevGevreyWeight 0 lam s)
      (mixedCoeffUncurry (signedRetainedSource m a alpha)) ≠ ⊤ := by
  rw [weightedCoeffSq_signedRetainedSource a ha,
    weightedCoeffSq_eq_sourceEnergy (D.finite alpha ha).1]
  exact (D.finite alpha ha).2

/-- The complete retained source norm has no extra spatial normalization factor. -/
theorem SourceDatum.sum_sqrt_weightedCoeffSq_signedRetainedSource
    {m : ℕ} {lam s : ℝ} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d} (D : SourceDatum m lam s u a) :
    (∑ alpha ∈ multiIndexLeDeg d m,
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 lam s)
        (mixedCoeffUncurry (signedRetainedSource m a alpha))).toReal) = sourceDatumSize D := by
  have hi : multiIndexLeDeg d m = multiIdx d m := by
    ext alpha
    simp only [mem_multiIndexLeDeg, mem_multiIdx]
  rw [hi, sourceDatumSize]
  apply Finset.sum_congr rfl
  intro alpha ha
  rw [weightedCoeffSq_signedRetainedSource a ha,
    weightedCoeffSq_eq_sourceEnergy (D.finite alpha ha).1]

end
end LandauDamping.IndepMV
