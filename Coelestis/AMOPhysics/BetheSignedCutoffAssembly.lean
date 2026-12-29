import Coelestis.AMOPhysics.BetheSumRuleExcited

/-!
# Bethe's signed channel principal value and finite-cutoff error (AM-17)

In the finite nonrelativistic dipole model, integrate the supplied mass-subtracted
kernel over photon energies between zero and the cutoff, deleting a symmetric
open interval of radius `exclusion` around an interior pole for a negative gap.
Excitation gaps are nonzero. A cutoff at least twice every gap magnitude keeps
the pole away from the endpoint and controls the error of the leading logarithm.

The two logarithms of the exclusion radius cancel exactly in the negative-gap
channel. The bounds on the logarithm then give a one-sided error for any finite
set of signed gaps with nonnegative transition strengths. The signed weight sum
is supplied for the assembly with the effective-gap formula. The kernel,
continuum spectrum, Coulomb contact value and hydrogen 2s effective gap are
physical inputs to the larger calculation.

Catalogue parent: AM-17. Written by GPT-6.2 Sol medium.
-/

open scoped BigOperators Interval
open Filter Set

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Positive gaps use the ordinary integral. Negative gaps use two integrals with a
symmetric neighborhood of the pole at `-gap` excluded. -/
noncomputable def betheSignedCutoffChannel (gap cutoff exclusion : ℝ) : ℝ :=
  if 0 < gap then
    ∫ k in (0 : ℝ)..cutoff, gap / (gap + k)
  else
    (∫ k in (0 : ℝ)..(-gap - exclusion), gap / (gap + k)) +
      ∫ k in (-gap + exclusion)..cutoff, gap / (gap + k)

/-- The signed channel integral equals the finite-cutoff logarithm as soon as the
deleted interval fits inside the integration range for a negative gap. -/
theorem bethe_signed_cutoff_channel_exact {gap cutoff exclusion : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hEnd : 0 < cutoff + gap)
    (hExclusion : 0 < exclusion)
    (hInterior : gap < 0 → exclusion < -gap ∧ exclusion < cutoff + gap) :
    betheSignedCutoffChannel gap cutoff exclusion = gap * Real.log ((cutoff + gap) / |gap|) := by
  by_cases hPos : 0 < gap
  · rw [betheSignedCutoffChannel, ite_eq_left hPos, abs_of_pos hPos]
    exact bethe_cutoff_integral hPos hCutoff.le
  · have hNeg : gap < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hGap
    obtain ⟨hLeft, hRight⟩ := hInterior hNeg
    have hLeftEndpoint : gap < -exclusion := by linarith
    have integrate_shift (a b : ℝ) :
        (∫ k in a..b, gap / (gap + k)) = gap * ∫ x in (a + gap)..(b + gap), x⁻¹ := by
      simp_rw [div_eq_mul_inv, add_comm gap]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (a := a) (b := b) (f := fun x : ℝ => x⁻¹) gap]
    rw [betheSignedCutoffChannel, ite_eq_right hPos, integrate_shift, integrate_shift,
      zero_add, show -gap - exclusion + gap = -exclusion by ring,
      show -gap + exclusion + gap = exclusion by ring,
      integral_inv_of_neg (hLeftEndpoint.trans (neg_lt_zero.mpr hExclusion))
        (neg_lt_zero.mpr hExclusion),
      integral_inv_of_pos hExclusion (hExclusion.trans hRight), abs_of_neg hNeg,
      Real.log_div (neg_ne_zero.mpr hExclusion.ne') hGap,
      Real.log_div hEnd.ne' hExclusion.ne',
      Real.log_div hEnd.ne' (neg_ne_zero.mpr hGap), Real.log_neg_eq_log,
      Real.log_neg_eq_log]
    ring

/-- The Cauchy principal value comes from a constant deleted-neighborhood
integral for all sufficiently small positive radii. -/
theorem bethe_signed_cutoff_principal_value {gap cutoff : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hEnd : 0 < cutoff + gap) :
    Tendsto (betheSignedCutoffChannel gap cutoff) (nhdsWithin 0 (Ioi 0))
      (nhds (gap * Real.log ((cutoff + gap) / |gap|))) := by
  have hAbs : 0 < |gap| := abs_pos.2 hGap
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hAbs hEnd)] with exclusion hRange
  symm
  refine bethe_signed_cutoff_channel_exact hGap hCutoff hEnd hRange.1 fun hNeg => ?_
  rw [← abs_of_neg hNeg]
  exact ⟨hRange.2.trans_le (min_le_left _ _), hRange.2.trans_le (min_le_right _ _)⟩

/-- With a cutoff at least twice the absolute gap, replacing the finite-cutoff
channel by its leading logarithm underestimates it by at most `2 * gap ^ 2 / cutoff`. -/
theorem bethe_signed_cutoff_channel_error {gap cutoff exclusion : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hScale : 2 * |gap| ≤ cutoff)
    (hExclusion : 0 < exclusion)
    (hInterior : gap < 0 → exclusion < -gap ∧ exclusion < cutoff + gap) :
    let error := betheSignedCutoffChannel gap cutoff exclusion -
      gap * Real.log (cutoff / |gap|)
    0 ≤ error ∧ error ≤ 2 * gap ^ 2 / cutoff := by
  dsimp only
  have hHalf : cutoff / 2 ≤ cutoff + gap := by
    linarith [neg_abs_le gap]
  have hEnd : 0 < cutoff + gap := by linarith
  rw [bethe_signed_cutoff_channel_exact hGap hCutoff hEnd hExclusion hInterior]
  have hAbs : |gap| ≠ 0 := abs_ne_zero.mpr hGap
  have hRatio : 0 < (cutoff + gap) / cutoff := div_pos hEnd hCutoff
  have hCorrection :
      gap * Real.log ((cutoff + gap) / |gap|) - gap * Real.log (cutoff / |gap|) =
        gap * Real.log ((cutoff + gap) / cutoff) := by
    rw [Real.log_div hEnd.ne' hAbs, Real.log_div hCutoff.ne' hAbs,
      Real.log_div hEnd.ne' hCutoff.ne']
    ring
  rw [hCorrection]
  rcases lt_or_gt_of_ne hGap with hNeg | hPos
  · have hRatioLe : (cutoff + gap) / cutoff ≤ 1 := (div_le_iff₀ hCutoff).2 (by linarith)
    have hLogBound : gap / (cutoff + gap) ≤ Real.log ((cutoff + gap) / cutoff) := by
      convert Real.one_sub_inv_le_log_of_pos hRatio using 1
      field_simp [hEnd.ne', hCutoff.ne']
      ring
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos hNeg.le (Real.log_nonpos hRatio.le hRatioLe)
    · calc
        gap * Real.log ((cutoff + gap) / cutoff) ≤ gap * (gap / (cutoff + gap)) :=
          mul_le_mul_of_nonpos_left hLogBound hNeg.le
        _ = gap ^ 2 / (cutoff + gap) := by ring
        _ ≤ gap ^ 2 / (cutoff / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg gap) (by positivity) hHalf
        _ = 2 * gap ^ 2 / cutoff := by ring
  · have hRatioGe : 1 ≤ (cutoff + gap) / cutoff := (le_div_iff₀ hCutoff).2 (by linarith)
    constructor
    · exact mul_nonneg hPos.le (Real.log_nonneg hRatioGe)
    · calc
        gap * Real.log ((cutoff + gap) / cutoff) ≤ gap * ((cutoff + gap) / cutoff - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hRatio) hPos.le
        _ = gap ^ 2 / cutoff := by
          field_simp [hCutoff.ne']
          ring
        _ ≤ 2 * gap ^ 2 / cutoff :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg gap]) hCutoff.le

/-- Summing the channel errors and collapsing the leading logarithms gives an
explicit bound on the signed finite-cutoff Bethe shift in the finite channel model. -/
theorem bethe_signed_cutoff_effective_gap_error {ι : Type*} [Fintype ι]
    (gap strength : ι → ℝ) (cutoff exclusion alpha Z rydberg n : ℝ)
    (hGap : ∀ i, gap i ≠ 0) (hStrength : ∀ i, 0 ≤ strength i) (hCutoff : 0 < cutoff)
    (hScale : ∀ i, 2 * |gap i| ≤ cutoff) (hExclusion : 0 < exclusion)
    (hInterior : ∀ i, gap i < 0 → exclusion < -gap i ∧ exclusion < cutoff + gap i)
    (hAlpha : 0 ≤ alpha)
    (hWeight : (∑ i, gap i * strength i) ≠ 0)
    (hSum : (∑ i, gap i * strength i) = 4 * alpha ^ 2 * Z ^ 4 * rydberg / n ^ 3) :
    let effectiveGap := Real.exp
      ((∑ i, (gap i * strength i) * Real.log |gap i|) / (∑ i, gap i * strength i))
    let error := 2 * alpha / (3 * Real.pi) *
        (∑ i, strength i * betheSignedCutoffChannel (gap i) cutoff exclusion) -
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / n ^ 3 *
        Real.log (cutoff / effectiveGap)
    0 ≤ error ∧ error ≤ 2 * alpha / (3 * Real.pi) *
      (∑ i, strength i * (2 * (gap i) ^ 2 / cutoff)) := by
  dsimp only
  rw [← bethe_leading_log_signed gap (fun i => gap i * strength i) cutoff alpha Z rydberg n
    hGap hCutoff hWeight hSum]
  let err := fun i => betheSignedCutoffChannel (gap i) cutoff exclusion -
    gap i * Real.log (cutoff / |gap i|)
  have hError i := bethe_signed_cutoff_channel_error (hGap i) hCutoff (hScale i)
    hExclusion (hInterior i)
  have hFactor : 0 ≤ 2 * alpha / (3 * Real.pi) := by positivity
  have hCombine :
      (∑ i, strength i * betheSignedCutoffChannel (gap i) cutoff exclusion) -
        (∑ i, (gap i * strength i) * Real.log (cutoff / |gap i|)) =
          ∑ i, strength i * err i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [err]
    ring
  rw [← mul_sub, hCombine]
  exact ⟨mul_nonneg hFactor (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hStrength i) (hError i).1),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hError i).2 (hStrength i)) hFactor⟩

end Coelestis.AMOPhysics
