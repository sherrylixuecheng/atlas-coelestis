import LandauDamping.Limit.SourceApproximation.RetainedIdentification
import LandauDamping.Limit.SourceApproximation.SourceBounds
import LandauDamping.Limit.SourceApproximation.ApproximationClasses

/-! # Quantitative facts for the actual source approximation

The approximation scale is clipped at one.  This totalizes the quantitative estimates over every
positive PDE scale without changing the germ at zero.  Every estimate below uses only the retained
source moments.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A totalized approximation scale in the proved window,
equal to `eps` near zero from the right. -/
def sourceApproximationScale (eps : ℝ) : ℝ :=
  if 0 < eps then min eps 1 else 1

theorem sourceApproximationScale_pos (eps : ℝ) : 0 < sourceApproximationScale eps := by
  by_cases heps : 0 < eps
  · simp only [sourceApproximationScale, if_pos heps]
    exact lt_min heps zero_lt_one
  · simp only [sourceApproximationScale, if_neg heps, zero_lt_one]

theorem sourceApproximationScale_le_one (eps : ℝ) : sourceApproximationScale eps ≤ 1 := by
  by_cases heps : 0 < eps
  · simp only [sourceApproximationScale, if_pos heps, min_le_right]
  · simp only [sourceApproximationScale, if_neg heps]
    exact le_rfl

theorem sourceApproximationScale_eq {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    sourceApproximationScale eps = eps := by
  simp only [sourceApproximationScale, if_pos heps, min_eq_left heps1]

/-- The actual approximation carrier, with its smoothing scale clipped to the proved window. -/
def boundedSourceApproxCarrier (eps : ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  sourceApproxCarrier (sourceApproximationScale eps) u

/-- The scale-independent cost of converting the source-size budget to sharp small data. -/
def sourceConstructionCost (d : ℕ) (P : LDParameters d) : ℝ :=
  sharpAbsorbConst P (datumRadius P) * sourceApproximationConst d P (Nat.floor P.m)

theorem sourceConstructionCost_pos (d : ℕ) (P : LDParameters d) :
    0 < sourceConstructionCost d P := by
  exact mul_pos (sharpAbsorbConst_pos P (datumRadius_nonneg P) (datumRadius_lt_lam1 P))
    (sourceApproximationConst_pos d P (Nat.floor P.m))

variable {P : LDParameters d}
variable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

/-- On retained moments the bounded physical carrier is the finite signed-source expression. -/
theorem boundedSourceApproxCarrier_eq_signedSourceApproximation
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {eps : ℝ} (_heps : 0 < eps) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    boundedSourceApproxCarrier eps u alpha =
      signedSourceApproximation P (sourceApproximationScale eps) a alpha := by
  exact sourceApproxCarrier_eq_sepsMoment_Jeps_signedRetainedSource D
    (source_lam1_pos P) (s_pos P) hs (sourceApproximationScale_pos eps)
    (sourceApproximationScale_le_one eps)
    (by simpa only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg] using ha)

/-- Every retained approximating coefficient is measurable on the product coefficient space. -/
theorem aestronglyMeasurable_boundedSourceApproxCarrier
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {eps : ℝ} (heps : 0 < eps) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    AEStronglyMeasurable (mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha))
      (coeffMeasure d d) := by
  rw [boundedSourceApproxCarrier_eq_signedSourceApproximation D hs heps ha]
  exact aestronglyMeasurable_sepsMoment (sourceApproximationScale eps)
    (fun beta => Jeps (sourceApproximationScale eps)
      (IndepMV.signedRetainedSource (Nat.floor P.m) a beta)) alpha
    (fun beta => aestronglyMeasurable_Jeps_of_memLp (sourceApproximationScale_pos eps) _
      (memLp_source_signed_fibre D beta) (source_signed_finite_one D beta))

/-- Source-radius Gevrey energy of every retained approximating coefficient is finite. -/
theorem weightedCoeffSq_boundedSourceApproxCarrier_ne_top
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {eps : ℝ} (heps : 0 < eps) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s)
      (mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha)) ≠ ⊤ := by
  rw [boundedSourceApproxCarrier_eq_signedSourceApproximation D hs heps ha]
  apply weightedCoeffSq_sepsMoment_ne_top_at_radius (sourceApproximationScale_pos eps)
    0 P.lam1 P.s (Nat.floor P.m) ha
  · intro beta k
    exact aestronglyMeasurable_Jeps_source_signed D (sourceApproximationScale_pos eps) beta k
  · intro beta hbeta
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (source_signed_finite D hbeta))
      (weightedCoeffSq_source_Jeps_le P (source_lam1_pos P).le le_rfl
        (sourceApproximationScale_pos eps) (sourceApproximationScale_le_one eps) _
        (fun k => (memLp_source_signed_fibre D beta k).aestronglyMeasurable))

/-- The retained source-size estimate holds uniformly at every positive PDE scale. -/
theorem sum_sqrt_boundedSourceApproxCarrier_le
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {eps : ℝ} (heps : 0 < eps) :
    (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s)
        (mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha))).toReal) ≤
      sourceApproximationConst d P (Nat.floor P.m) * IndepMV.sourceDatumSize D := by
  calc
    _ = ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s)
          (mixedCoeffUncurry (signedSourceApproximation P
            (sourceApproximationScale eps) a alpha))).toReal := by
      apply Finset.sum_congr rfl
      intro alpha halpha
      rw [boundedSourceApproxCarrier_eq_signedSourceApproximation D hs heps halpha]
    _ ≤ _ := sum_sqrt_signedSourceApproximation_le D (sourceApproximationScale_pos eps)
      (sourceApproximationScale_le_one eps)

/-- The retained signed source has finite energy at every nonnegative bare Sobolev order. -/
theorem weightedCoeffSq_signedRetainedSource_sobolev_ne_top
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    {q : ℝ} (hq : 0 ≤ q) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)) ≠ ⊤ := by
  let K := polyGevAbsorbConst q (P.lam1 / 2) P.s
  have hhalf : weightedCoeffSq (sobolevGevreyWeight 0 (P.lam1 / 2) P.s)
      (mixedCoeffUncurry (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)) ≠ ⊤ :=
    ne_top_of_le_ne_top (source_signed_finite D ha) (weightedCoeffSq_mono_weight
      (fun k eta => sobolevGevreyWeight_mono_lam (by linarith [source_lam1_pos P])
        0 P.s k eta) _)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hhalf)
    (weightedCoeffSq_le_of_le_mul
      (polyGevAbsorbConst_nonneg hq (by linarith [source_lam1_pos P]) (s_pos P).le)
      (sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius hq
        (source_lam1_pos P) (s_pos P)) _)

/-- The actual approximation has finite energy at every nonnegative bare Sobolev order. -/
theorem weightedCoeffSq_boundedSourceApproxCarrier_sobolev_ne_top
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {q eps : ℝ} (hq : 0 ≤ q) (heps : 0 < eps) {alpha : Fin d → ℕ}
    (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha)) ≠ ⊤ := by
  let K := polyGevAbsorbConst q (P.lam1 / 2) P.s
  have hhalf : weightedCoeffSq (sobolevGevreyWeight 0 (P.lam1 / 2) P.s)
      (mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha)) ≠ ⊤ :=
    ne_top_of_le_ne_top (weightedCoeffSq_boundedSourceApproxCarrier_ne_top D hs heps ha)
      (weightedCoeffSq_mono_weight
        (fun k eta => sobolevGevreyWeight_mono_lam (by linarith [source_lam1_pos P])
          0 P.s k eta) _)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hhalf)
    (weightedCoeffSq_le_of_le_mul
      (polyGevAbsorbConst_nonneg hq (by linarith [source_lam1_pos P]) (s_pos P).le)
      (sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius hq
        (source_lam1_pos P) (s_pos P)) _)

/-- Clipping the approximation scale does not change convergence to the signed retained source. -/
theorem tendsto_xlowNorm_boundedSourceApproxCarrier
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {q : ℝ} (hq : 0 ≤ q) :
    Filter.Tendsto (fun eps => xlowNorm P q (fun alpha => mixedCoeffUncurry
      (boundedSourceApproxCarrier eps u alpha -
        IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_xlowNorm_signedSourceApproximation D hq
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with eps heps heps1
  have heq : sourceApproximationScale eps = eps := sourceApproximationScale_eq heps heps1.le
  rw [xlowNorm_def, xlowNorm_def]
  apply Finset.sum_congr rfl
  intro alpha halpha
  rw [boundedSourceApproxCarrier_eq_signedSourceApproximation D hs heps halpha, heq]

/-- The actual source approximation is sharp-small at the datum radius with a uniform cost. -/
theorem smallDataAt_boundedSourceApproxCarrier
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a) (hs : P.s < 1)
    {eps eps0 : ℝ} (heps : 0 < eps) (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0) :
    SmallDataAt P (datumRadius P)
      (fun alpha => mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha))
      (sourceConstructionCost d P * eps0) := by
  have hbudget := (sum_sqrt_boundedSourceApproxCarrier_le D hs heps).trans
    (mul_le_mul_of_nonneg_left hsize
      (sourceApproximationConst_pos d P (Nat.floor P.m)).le)
  have h := smallDataAt_of_sourceBudget P (datumRadius_nonneg P)
    (datumRadius_lt_lam1 P)
    (mul_pos (sourceApproximationConst_pos d P (Nat.floor P.m)) heps0)
    (fun alpha halpha => weightedCoeffSq_boundedSourceApproxCarrier_ne_top D hs heps halpha)
    hbudget
  simpa only [sourceConstructionCost, mul_assoc] using h

end

end LandauDamping.Limit
