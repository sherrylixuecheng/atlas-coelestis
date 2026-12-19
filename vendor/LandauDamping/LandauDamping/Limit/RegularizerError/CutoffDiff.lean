import LandauDamping.Limit.RegularizerError

/-!
# The mode-cutoff part of the regularizer error

This module isolates the quantitative estimate for `Pi_epsilon - 1`.  It uses only the landed
high-frequency cutoff lemma and does not involve the velocity heat kernel.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-- If the cutoff is not one, the bare Sobolev weight gains the full spectral-gap power
`epsilon ^ nu`. -/
theorem sobolevWeight_le_of_Pieps_ne_one (P : LDParameters d) {q0 t eps : ℝ}
    (hq0 : q0Admissible P q0) (heps : 0 < eps) {k : LatticeVec d}
    (hne : Pieps eps k ≠ 1) (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q0 k eta
      ≤ eps ^ nuOf P q0 *
          sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
  have hB : 0 < mixedBracket k eta := mixedBracket_pos k eta
  have hnu : 0 < nuOf P q0 := nuOf_pos hq0
  have hinv : 0 < eps⁻¹ := inv_pos.mpr heps
  have hk : eps⁻¹ < latticeNorm k := by
    by_contra hcon
    exact hne (Pieps_eq_one_of_le (not_lt.mp hcon))
  have hBge : eps⁻¹ < mixedBracket k eta :=
    lt_of_lt_of_le hk (latticeNorm_le_mixedBracket k eta)
  have hdecay : mixedBracket k eta ^ (-nuOf P q0) ≤ eps ^ nuOf P q0 := by
    have hmono : (eps⁻¹) ^ nuOf P q0 ≤ mixedBracket k eta ^ nuOf P q0 :=
      Real.rpow_le_rpow hinv.le hBge.le hnu.le
    have hpos : 0 < (eps⁻¹) ^ nuOf P q0 := Real.rpow_pos_of_pos hinv _
    have hval : ((eps⁻¹) ^ nuOf P q0)⁻¹ = eps ^ nuOf P q0 := by
      rw [Real.inv_rpow heps.le, inv_inv]
    rw [Real.rpow_neg hB.le, ← hval]
    exact inv_anti₀ hpos hmono
  have hsplit : sobolevWeight q0 k eta
      = sobolevWeight (P.sigma + 1) k eta * mixedBracket k eta ^ (-nuOf P q0) := by
    rw [sobolevWeight_apply, sobolevWeight_apply, ← Real.rpow_add hB]
    congr 1
    rw [nuOf]
    ring
  have hgev : sobolevWeight (P.sigma + 1) k eta
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta :=
    sobolevWeight_le_sobolevGevreyWeight P t le_rfl k eta
  have hG0 : 0 ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta :=
    (sobolevGevreyWeight_pos _ _ _ k eta).le
  rw [hsplit]
  calc
    sobolevWeight (P.sigma + 1) k eta * mixedBracket k eta ^ (-nuOf P q0)
        ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta * eps ^ nuOf P q0 :=
      mul_le_mul hgev hdecay (Real.rpow_nonneg hB.le _) hG0
    _ = eps ^ nuOf P q0 *
        sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by ring

/-- The mode cutoff converges to one in `X_low` at the full spectral-gap rate.

The finiteness hypothesis is required because `gevreyNormB` is defined through `ENNReal.toReal`;
without it an infinite weighted square has junk real norm `0`, and the claimed estimate is false.
-/
theorem Pieps_sub_one_xlow_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {eps t M : ℝ} (heps : 0 < eps) (_ht : 0 ≤ t)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) ≤ M) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
        (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta))
      ≤ eps ^ nuOf P q0 * M := by
  have hrate0 : 0 ≤ eps ^ nuOf P q0 := Real.rpow_nonneg heps.le _
  have hper : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (fun k eta =>
          (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta))
        ≤ eps ^ nuOf P q0 * gevreyNormB P t (mixedCoeffUncurry (b alpha)) := by
    intro alpha halpha
    have htransfer : weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (fun k eta =>
          (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta))
        ≤ weightedCoeffSq
            (fun k eta => eps ^ nuOf P q0 *
              sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
            (mixedCoeffUncurry (b alpha)) := by
      refine weightedCoeffSq_le_of_weight_norm_le
        (fun k eta => (sobolevWeight_pos q0 k eta).le)
        (fun k eta => mul_nonneg hrate0
          (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
        (fun k eta => ?_)
      by_cases hcut : Pieps eps k = 1
      · simp only [mixedCoeffUncurry_apply, hcut, Complex.ofReal_one, one_mul, sub_self,
          norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hrate0
          (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le) (norm_nonneg _)
      · have hk : eps⁻¹ < latticeNorm k := by
          by_contra hcon
          exact hcut (Pieps_eq_one_of_le (not_lt.mp hcon))
        have hzero : Pieps eps k = 0 := Pieps_eq_zero_of_lt hk
        simp only [mixedCoeffUncurry_apply, hzero, Complex.ofReal_zero, zero_mul, zero_sub,
          norm_neg]
        exact mul_le_mul_of_nonneg_right
          (sobolevWeight_le_of_Pieps_ne_one P hq0 heps hcut eta) (norm_nonneg _)
    have hne : weightedCoeffSq
        (fun k eta => eps ^ nuOf P q0 *
          sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (weightedCoeffSq_le_of_le_mul hrate0
        (fun k eta => le_rfl) (mixedCoeffUncurry (b alpha)))
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hfin alpha halpha)
    calc
      sobolevNormQ q0 (mixedCoeffUncurry (fun k eta =>
          (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta))
          ≤ Real.sqrt (weightedCoeffSq
              (fun k eta => eps ^ nuOf P q0 *
                sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
              (mixedCoeffUncurry (b alpha))).toReal := by
        rw [sobolevNormQ_def]
        exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hne htransfer)
      _ ≤ eps ^ nuOf P q0 * gevreyNormB P t (mixedCoeffUncurry (b alpha)) :=
        coeffNorm_const_mul_gevrey P t hrate0 _ (hfin alpha halpha)
  calc
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
        (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta))
        ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          eps ^ nuOf P q0 * gevreyNormB P t (mixedCoeffUncurry (b alpha)) :=
      Finset.sum_le_sum hper
    _ = eps ^ nuOf P q0 * ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (b alpha)) := by
      rw [Finset.mul_sum]
    _ ≤ eps ^ nuOf P q0 * M := mul_le_mul_of_nonneg_left hM hrate0

end Limit

end LandauDamping
