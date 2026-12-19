import LandauDamping.Physical.SourceScatteringMoments

/-! # Independent normalization of the source scattering conclusion -/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The independent mixed Gevrey norm and the internal coefficient norm are the same
quantity on a measurable coefficient representative with finite weighted energy. -/
theorem IndepMV.gevMixedNorm_eq_gevL2Norm
    {lam s : ℝ} {a : MixedCoeffField d d}
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s)
      (mixedCoeffUncurry a) ≠ ⊤) :
    gevMixedNorm lam s a = Limit.gevL2Norm lam s (mixedCoeffUncurry a) := by
  rw [gevMixedNorm, Limit.gevL2Norm]
  congr 1
  rw [Limit.weightedCoeffSq_toReal_eq_integral_sqNorm
    (sobolevGevreyWeight (0 : ℝ) lam s)
    (fun k => measurable_sobolevGevreyWeight (0 : ℝ) lam s k)
    (fun k eta => sobolevGevreyWeight_nonneg (0 : ℝ) lam s k eta) a hmeas]
  have hms : AEStronglyMeasurable
      (fun p : CoeffIndex d d =>
        (sobolevGevreyWeight 0 lam s p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    have hw : Measurable (fun p : CoeffIndex d d =>
        sobolevGevreyWeight 0 lam s p.1 p.2) :=
      measurable_weight_uncurry (measurable_sobolevGevreyWeight 0 lam s)
    exact (hw.aestronglyMeasurable.mul hmeas.norm).pow 2
  have hint : Integrable
      (fun p : CoeffIndex d d =>
        (sobolevGevreyWeight 0 lam s p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    refine ⟨hms, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [← IndepMV.gevWeight_eq_sobolevGevreyWeight]
    have he := IndepMV.weightedCoeffSq_eq_sourceEnergy hmeas lam s
    rw [show (Measure.count.prod volume : Measure (CoeffIndex d d)) =
      coeffMeasure d d from rfl] at he
    rw [← he]
    exact lt_top_iff_ne_top.mpr hfin
  rw [integral_coeffMeasure_eq_tsum_integral _ hint]
  apply tsum_congr
  intro k
  apply integral_congr_ae
  filter_upwards with eta
  rw [IndepMV.gevWeight_eq_sobolevGevreyWeight]

/-- Multiplying a finite coefficient field by a complex scalar scales its internal Gevrey norm
by the scalar norm. -/
theorem Limit.gevL2Norm_smul {lam s : ℝ} (c : ℂ) (a : CoeffIndex d d → ℂ) :
    gevL2Norm lam s (c • a) = ‖c‖ * gevL2Norm lam s a := by
  rw [gevL2Norm, gevL2Norm, weightedCoeffSq_smul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg c), Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg c)]

/-- The source-facing scattering coefficient: velocity-moment sign followed by the spatial
Fourier normalization. -/
def IndepMV.normalizedScatteringCoeff
    (A : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  fun k eta => (PeriodicSynthesis.fourierModeNormalization d : ℂ) *
    (-1 : ℂ) ^ (∑ i, alpha i) * A alpha k eta

/-- Exact norm conversion for the normalized signed difference used in the public scattering
display. The sign has unit norm; the only surviving factor is `ν_d`. -/
theorem IndepMV.gevMixedNorm_normalizedScatteringCoeff_sub
    {lam s : ℝ} {A B : (Fin d → ℕ) → MixedCoeffField d d} (alpha : Fin d → ℕ)
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry (A alpha - B alpha))
      (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s)
      (mixedCoeffUncurry (A alpha - B alpha)) ≠ ⊤) :
    gevMixedNorm lam s
        (normalizedScatteringCoeff A alpha - normalizedScatteringCoeff B alpha) =
      PeriodicSynthesis.fourierModeNormalization d *
        Limit.gevL2Norm lam s (mixedCoeffUncurry (A alpha - B alpha)) := by
  let c : ℂ := (PeriodicSynthesis.fourierModeNormalization d : ℂ) *
    (-1 : ℂ) ^ (∑ i, alpha i)
  have heq : normalizedScatteringCoeff A alpha - normalizedScatteringCoeff B alpha =
      c • (A alpha - B alpha) := by
    funext k eta
    simp only [normalizedScatteringCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    ring
  have hunc : mixedCoeffUncurry (c • (A alpha - B alpha)) =
      c • mixedCoeffUncurry (A alpha - B alpha) := by
    funext p
    rfl
  rw [heq, gevMixedNorm_eq_gevL2Norm]
  · rw [hunc, Limit.gevL2Norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg
        (PeriodicSynthesis.fourierModeNormalization_nonneg d)]
  · rw [hunc]
    exact hmeas.const_smul c
  · rw [hunc, weightedCoeffSq_smul]
    exact ENNReal.mul_ne_top (by simp) hfin

/-- Assembly of an internal summed scattering estimate into the signed, spatially normalized
public coefficient convention. The source size and stretched-exponential factor are unchanged;
the fixed spatial normalization multiplies the uniform prefactor. -/
theorem IndepMV.normalizedScatteringRate_of_internal
    {lam s C eps rate : ℝ} {N : ℕ}
    {A : ℝ → (Fin d → ℕ) → MixedCoeffField d d}
    {B : (Fin d → ℕ) → MixedCoeffField d d}
    (hmeas : ∀ t, 0 ≤ t → ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (A t alpha - B alpha))
        (coeffMeasure d d))
    (hfin : ∀ t, 0 ≤ t → ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s)
        (mixedCoeffUncurry (A t alpha - B alpha)) ≠ ⊤)
    (hrate : ∀ t, 0 ≤ t →
      ∑ alpha ∈ multiIndexLeDeg d N,
        Limit.gevL2Norm lam s (mixedCoeffUncurry (A t alpha - B alpha)) ≤
          C * eps * Real.exp (-(rate * jbr t ^ s))) :
  ∀ t, 0 ≤ t →
      ∑ alpha ∈ multiIndexLeDeg d N,
        gevMixedNorm lam s
          (normalizedScatteringCoeff (A t) alpha - normalizedScatteringCoeff B alpha) ≤
        (PeriodicSynthesis.fourierModeNormalization d * C) * eps *
          Real.exp (-(rate * jbr t ^ s)) := by
  intro t ht
  have heq : (∑ alpha ∈ multiIndexLeDeg d N,
      gevMixedNorm lam s
        (normalizedScatteringCoeff (A t) alpha - normalizedScatteringCoeff B alpha)) =
      PeriodicSynthesis.fourierModeNormalization d *
        ∑ alpha ∈ multiIndexLeDeg d N,
          Limit.gevL2Norm lam s (mixedCoeffUncurry (A t alpha - B alpha)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro alpha halpha
    exact gevMixedNorm_normalizedScatteringCoeff_sub alpha
      (hmeas t ht alpha halpha) (hfin t ht alpha halpha)
  rw [heq]
  calc
    _ ≤ PeriodicSynthesis.fourierModeNormalization d *
        (C * eps * Real.exp (-(rate * jbr t ^ s))) :=
      mul_le_mul_of_nonneg_left (hrate t ht)
        (PeriodicSynthesis.fourierModeNormalization_nonneg d)
    _ = _ := by ring


end

end LandauDamping
