import LandauDamping.Book.Independent.SourceNormAgreement

/-! # Exact zero finite source data

The finite source size is a genuine norm on the physical datum.  It is enough to inspect the
retained zeroth coefficient: zero size makes that coefficient vanish almost everywhere, and the
source's synthesis identity then makes the physical function vanish pointwise.
-/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory MultiIndex
open scoped ENNReal

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

/-- A finite source datum of exact size zero is the zero physical datum, pointwise. -/
theorem SourceDatum.eq_zero_of_sourceDatumSize_eq_zero
    (D : SourceDatum m lam s u a) (hzero : sourceDatumSize D = 0) :
    ∀ x v, u x v = 0 := by
  classical
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d m := by
    simp [mem_multiIndexLeDeg]
  have hz' : (0 : Fin d → ℕ) ∈ multiIdx d m := by
    simp [mem_multiIdx]
  have hnn : ∀ alpha ∈ multiIndexLeDeg d m,
      0 ≤ Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 lam s)
        (mixedCoeffUncurry (signedRetainedSource m a alpha))).toReal :=
    fun _ _ => Real.sqrt_nonneg _
  have hsum0 : (∑ alpha ∈ multiIndexLeDeg d m,
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 lam s)
        (mixedCoeffUncurry (signedRetainedSource m a alpha))).toReal) = 0 := by
    rw [D.sum_sqrt_weightedCoeffSq_signedRetainedSource, hzero]
  have hsqrt : Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 lam s)
      (mixedCoeffUncurry (signedRetainedSource m a 0))).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 0 hz
  have htoReal : (weightedCoeffSq (sobolevGevreyWeight 0 lam s)
      (mixedCoeffUncurry (signedRetainedSource m a 0))).toReal = 0 :=
    (Real.sqrt_eq_zero ENNReal.toReal_nonneg).mp hsqrt
  have hfin : weightedCoeffSq (sobolevGevreyWeight 0 lam s)
      (mixedCoeffUncurry (signedRetainedSource m a 0)) ≠ ⊤ :=
    D.weightedCoeffSq_signedRetainedSource_ne_top hz'
  have henergy : weightedCoeffSq (sobolevGevreyWeight 0 lam s)
      (mixedCoeffUncurry (signedRetainedSource m a 0)) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp htoReal with h | h
    · exact h
    · exact absurd h hfin
  have hsigned : signedRetainedSource m a 0 = a 0 := by
    funext k eta
    rw [signedRetainedSource_apply a hz']
    simp
  rw [hsigned] at henergy
  have hmeas : AEStronglyMeasurable (mixedCoeffUncurry (a 0)) (coeffMeasure d d) :=
    (D.finite 0 hz').1
  have hwmeas : Measurable (fun p : CoeffIndex d d =>
      sobolevGevreyWeight 0 lam s p.1 p.2) :=
    measurable_from_prod_countable_right fun k => measurable_sobolevGevreyWeight 0 lam s k
  have hintMeas : AEMeasurable (fun p : CoeffIndex d d =>
      ENNReal.ofReal (sobolevGevreyWeight 0 lam s p.1 p.2) ^ 2 *
        ‖mixedCoeffUncurry (a 0) p‖ₑ ^ 2) (coeffMeasure d d) :=
    ((hwmeas.ennreal_ofReal.pow_const 2).aemeasurable).mul (hmeas.enorm.pow_const 2)
  rw [weightedCoeffSq_eq_lintegral (measurable_sobolevGevreyWeight 0 lam s) hmeas] at henergy
  have hpoint := (lintegral_eq_zero_iff' hintMeas).mp henergy
  have hae : mixedCoeffUncurry (a 0) =ᵐ[coeffMeasure d d] 0 := by
    filter_upwards [hpoint] with p hp
    have hwpos : ENNReal.ofReal (sobolevGevreyWeight 0 lam s p.1 p.2) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 ?_
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact sobolevGevreyWeight_pos 0 lam s p.1 p.2
    have hsq : ‖mixedCoeffUncurry (a 0) p‖ₑ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact absurd h hwpos
      · exact h
    have hn : ‖mixedCoeffUncurry (a 0) p‖ₑ = 0 := by
      simpa using (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    exact enorm_eq_zero.mp hn
  intro x v
  have hu : u x v = ∑' k : Fin d → ℤ,
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta : EuclideanSpace ℝ (Fin d), a 0 k eta * velChar eta v) * posChar k x := by
    simpa [IsMixedSynthesis, velMonomial] using D.synthesis 0 hz' x v
  rw [hu]
  have hi (k : Fin d → ℤ) : (∫ eta, a 0 k eta * velChar eta v) = 0 := by
    have hk := ae_slice_of_ae_coeffMeasure hae k
    calc
      (∫ eta, a 0 k eta * velChar eta v) =
          ∫ _eta : EuclideanSpace ℝ (Fin d), (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [hk] with eta heta
        simpa [mixedCoeffUncurry_apply] using congrArg (fun z => z * velChar eta v) heta
      _ = (0 : ℂ) := by simp
  simp_rw [hi]
  simp

end

end LandauDamping.IndepMV
