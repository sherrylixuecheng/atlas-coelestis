import LandauDamping.Limit.SourceApproximation.CoherentHeat
import LandauDamping.Limit.SourceApproximation.CutoffBound

/-! # Uniform retained budget of the combined source approximation
Both operators are bounded at the source radius. The constant is fixed before the datum and
the approximation scale; qualitative Schwartz seminorms do not enter it.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal
noncomputable section
variable {d : ℕ}

/-- The combined retained-moment cutoff cost. -/
def sourceApproximationConst (d : ℕ) (P : LDParameters d) (N : ℕ) : ℝ :=
  ((multiIndexLeDeg d N).card : ℝ) * Nonlinear.GammaConst d N * sourceCutoffConst d P

theorem sourceApproximationConst_pos (d : ℕ) (P : LDParameters d) (N : ℕ) :
    0 < sourceApproximationConst d P N := by
  have hc : 0 < (multiIndexLeDeg d N).card :=
    Finset.card_pos.mpr ⟨0, by simp [mem_multiIndexLeDeg]⟩
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hc) (Nonlinear.GammaConst_pos d N))
    (sourceCutoffConst_pos d P)

/-- Finite retained weighted energy survives coherent smoothing at an arbitrary radius. -/
theorem weightedCoeffSq_sepsMoment_ne_top_at_radius {eps : ℝ} (heps : 0 < eps)
    (r mu s : ℝ) (N : ℕ) {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d N)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ beta k, AEStronglyMeasurable (b beta k) volume)
    (hfin : ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry (b beta)) ≠ ⊤) :
    weightedCoeffSq (sobolevGevreyWeight r mu s)
      (mixedCoeffUncurry (sepsMoment eps b alpha)) ≠ ⊤ := by
  have hR : ENNReal.ofReal (Nonlinear.GammaConst d N) *
      ∑ beta ∈ multiIndexLeDeg d N,
        ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun beta hbeta =>
        (ennMixedL2_directGevreyMul_ne_top r mu s (b beta) (hfin beta hbeta)).lt_top).ne
  have hL := ne_top_of_le_ne_top hR
    (ennMixedL2_directGevreyMul_sepsMoment_le heps r mu s N ha b hb)
  rw [← ennMixedL2_directGevreyMul_sq]
  exact ENNReal.pow_ne_top hL

/-- Combined cutoff and coherent smoothing have a scale-independent source-radius budget.
Measurability is explicit for both families; applications may zero-extend outside the retained
index set without imposing source hypotheses there. -/
theorem sum_sqrt_weightedCoeffSq_sepsMoment_Jeps_le
    (P : LDParameters d) (N : ℕ) {mu eps : ℝ}
    (hmu : 0 ≤ mu) (hmu1 : mu ≤ P.lam1) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ beta k, AEStronglyMeasurable (b beta k) volume)
    (hJb : ∀ beta k, AEStronglyMeasurable (Jeps eps (b beta) k) volume)
    (hfin : ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s) (mixedCoeffUncurry (b beta)) ≠ ⊤) :
    (∑ alpha ∈ multiIndexLeDeg d N,
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (sepsMoment eps (fun beta => Jeps eps (b beta)) alpha))).toReal) ≤
    sourceApproximationConst d P N * ∑ beta ∈ multiIndexLeDeg d N,
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (b beta))).toReal := by
  have hJfin : ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (Jeps eps (b beta))) ≠ ⊤ := by
    intro beta hbeta
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hfin beta hbeta))
      (weightedCoeffSq_source_Jeps_le P hmu hmu1 heps heps1 (b beta) (hb beta))
  calc
    _ ≤ ∑ _alpha ∈ multiIndexLeDeg d N,
        Nonlinear.GammaConst d N * ∑ beta ∈ multiIndexLeDeg d N,
          Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
            (mixedCoeffUncurry (Jeps eps (b beta)))).toReal := by
      exact Finset.sum_le_sum fun alpha ha =>
        sqrt_weightedCoeffSq_sepsMoment_le_at_radius heps 0 mu P.s N ha _ hJb hJfin
    _ ≤ ∑ _alpha ∈ multiIndexLeDeg d N,
        Nonlinear.GammaConst d N * ∑ beta ∈ multiIndexLeDeg d N,
          (sourceCutoffConst d P * Real.sqrt (weightedCoeffSq
            (sobolevGevreyWeight 0 mu P.s) (mixedCoeffUncurry (b beta))).toReal) := by
      apply Finset.sum_le_sum
      intro alpha _
      apply mul_le_mul_of_nonneg_left _ (Nonlinear.GammaConst_pos d N).le
      exact Finset.sum_le_sum fun beta hbeta =>
        sqrt_weightedCoeffSq_source_Jeps_le P hmu hmu1 heps heps1 (b beta) (hb beta)
          (hfin beta hbeta)
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, sourceApproximationConst]
      ring

end
end LandauDamping.Limit
