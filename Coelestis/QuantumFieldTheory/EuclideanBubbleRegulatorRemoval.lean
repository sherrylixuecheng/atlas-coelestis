import Coelestis.QuantumFieldTheory.EuclideanBubbleInvariantContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Zero-momentum subtraction and regulator removal for the Euclidean scalar bubble (QF-32)

The zero-invariant subtraction cancels the constant log of the squared
Pauli–Villars mass. For an invariant with norm at most twice that squared
mass, the remaining equal-regulator-mass logarithm is uniformly bounded
on the Feynman parameter interval. Its integral tends to zero as the
regulator mass tends to positive infinity. The same result applies to
the actual four-dimensional Euclidean momentum integral at a spacelike
invariant, using its established equality with the parameter integral.

The complex statements concern values of the principal-log integral at
fixed invariant. Boundary-value limits and Lorentzian contours are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The physical log integral with its additive constant fixed at zero invariant. -/
noncomputable def euclideanBubbleZeroSubtracted (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (bubbleInvariantLog a b 0 - bubbleInvariantLog a b z)

/-- After zero-invariant subtraction the regulator error is bounded by
an explicit inverse-square estimate. The physical mass terms cancel. -/
theorem euclidean_bubble_pv_zero_subtracted_error (a b M : ℝ) (z : ℂ)
    (hM : 0 < M) (hz : ‖z‖ ≤ 2 * M ^ 2) :
    ‖(euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0) -
      euclideanBubbleZeroSubtracted a b z‖ ≤
      (Real.pi ^ 2 * (3 / 8) * ‖z‖) * (M ^ 2)⁻¹ := by
  let u (x : ℝ) : ℂ := -(z * ((x * (1 - x) : ℝ) : ℂ)) / ((M ^ 2 : ℝ) : ℂ)
  let g (x : ℝ) : ℂ := Complex.log (1 + u x)
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hu {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖u x‖ ≤ ‖z‖ * (1 / 4) / M ^ 2 := by
    have hq : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    simpa only [u, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_pos hM2] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (norm_nonneg z)) hM2.le
  have huHalf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖u x‖ ≤ 1 / 2 := by
    apply (hu hx).trans
    apply (div_le_iff₀ hM2).mpr
    linarith
  have hSlit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 + u x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((huHalf hx).trans_lt (by norm_num))
  have huC : Continuous u := by
    unfold u
    fun_prop
  have hgInt : IntegrableOn g (Icc (0 : ℝ) 1) :=
    ((continuous_const.add huC).continuousOn.clog (fun _ hx ↦ hSlit hx)).integrableOn_Icc
  have hconst (c : ℂ) : (∫ _ : ℝ in Icc (0 : ℝ) 1, c) = c := by
    simp [Measure.real, Real.volume_Icc]
  have hZero : bubbleInvariantLog M M 0 = (Real.log (M ^ 2) : ℂ) := by
    unfold bubbleInvariantLog
    rw [← hconst (Real.log (M ^ 2) : ℂ)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    have hDen : bubbleInvariantDenominator M M 0 x = ((M ^ 2 : ℝ) : ℂ) := by
      simp only [bubbleInvariantDenominator, zero_mul, sub_zero, Complex.ofReal_inj]
      unfold unequalBubbleDenominator
      ring
    dsimp only
    rw [hDen, Complex.ofReal_log hM2.le]
  have hSplit : bubbleInvariantLog M M z =
      (Real.log (M ^ 2) : ℂ) + ∫ x in Icc (0 : ℝ) 1, g x := by
    unfold bubbleInvariantLog
    conv_rhs => rw [← hconst (Real.log (M ^ 2) : ℂ)]
    rw [← integral_add (integrable_const (Real.log (M ^ 2) : ℂ)) hgInt]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hReal : unequalBubbleDenominator M M 0 x = M ^ 2 := by
      unfold unequalBubbleDenominator
      ring
    have hCast : ((M ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM2.ne'
    have hDen : bubbleInvariantDenominator M M z x = ((M ^ 2 : ℝ) : ℂ) * (1 + u x) := by
      rw [bubbleInvariantDenominator, hReal]
      dsimp [u]
      field_simp
      ring
    dsimp only
    rw [hDen, Complex.log_ofReal_mul hM2 (Complex.mem_slitPlane_iff_arg.mp (hSlit hx)).2]
  have hBound : ‖∫ x in Icc (0 : ℝ) 1, g x‖ ≤ (3 / 8) * ‖z‖ * (M ^ 2)⁻¹ := by
    have hVol : volume (Icc (0 : ℝ) 1) < ⊤ := measure_Icc_lt_top
    have hAE : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
        ‖g x‖ ≤ (3 / 8) * ‖z‖ * (M ^ 2)⁻¹ := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
        with x hx
      calc
        ‖g x‖ ≤ (3 / 2) * ‖u x‖ := Complex.norm_log_one_add_half_le_self (huHalf hx)
        _ ≤ (3 / 2) * (‖z‖ * (1 / 4) / M ^ 2) := by
          exact mul_le_mul_of_nonneg_left (hu hx) (by norm_num)
        _ = (3 / 8) * ‖z‖ * (M ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
    simpa [Measure.real, Real.volume_Icc] using norm_setIntegral_le_of_norm_le_const_ae hVol hAE
  have hError :
      (euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0) -
        euclideanBubbleZeroSubtracted a b z =
      (Real.pi : ℂ) ^ 2 * ∫ x in Icc (0 : ℝ) 1, g x := by
    unfold euclideanBubblePVAnalytic euclideanBubbleZeroSubtracted
    rw [hSplit, hZero]
    ring
  rw [hError, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    Real.pi ^ 2 * ‖∫ x in Icc (0 : ℝ) 1, g x‖ ≤
      Real.pi ^ 2 * ((3 / 8) * ‖z‖ * (M ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ = (Real.pi ^ 2 * (3 / 8) * ‖z‖) * (M ^ 2)⁻¹ := by ring

/-- At fixed invariant the zero-subtracted analytic bubble has a limit
as the Pauli–Villars mass tends to positive infinity. -/
theorem euclidean_bubble_pv_zero_subtracted_tendsto (a b : ℝ) (z : ℂ) :
    Tendsto (fun M : ℝ ↦ euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0)
      atTop (𝓝 (euclideanBubbleZeroSubtracted a b z)) := by
  have hPow : Tendsto (fun M : ℝ ↦ M ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hInv : Tendsto (fun M : ℝ ↦ (M ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hPow
  have hBound := hInv.const_mul (Real.pi ^ 2 * (3 / 8) * ‖z‖)
  rw [mul_zero] at hBound
  have hErr : Tendsto (fun M : ℝ ↦
      (euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0) -
        euclideanBubbleZeroSubtracted a b z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hBound
    filter_upwards [eventually_gt_atTop (0 : ℝ), hPow.eventually_ge_atTop (‖z‖ / 2)]
      with M hM hz
    exact euclidean_bubble_pv_zero_subtracted_error a b M z hM (by linarith)
  simpa only [sub_add_cancel, zero_add] using
    hErr.add_const (euclideanBubbleZeroSubtracted a b z)

/-- For positive physical masses the difference of the actual regulated
four-dimensional Euclidean integrals converges to the subtracted log integral. -/
theorem euclidean_bubble_pv_spacelike_zero_subtracted_tendsto (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (p : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun M : ℝ ↦
      (((∫ ℓ, euclideanBubblePV a b M p ℓ) -
        (∫ ℓ, euclideanBubblePV a b M 0 ℓ) : ℝ) : ℂ))
      atTop (𝓝 (euclideanBubbleZeroSubtracted a b ((-‖p‖ ^ 2 : ℝ) : ℂ))) := by
  refine (euclidean_bubble_pv_zero_subtracted_tendsto a b ((-‖p‖ ^ 2 : ℝ) : ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hZero := euclidean_bubble_pv_analytic_spacelike a b M ha hb hM 0
  simp only [norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), neg_zero, Complex.ofReal_zero]
    at hZero
  rw [euclidean_bubble_pv_analytic_spacelike a b M ha hb hM p, hZero, Complex.ofReal_sub]

end Coelestis.QuantumFieldTheory
