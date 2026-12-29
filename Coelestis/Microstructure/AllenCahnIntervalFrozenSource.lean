import Coelestis.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MK-14 · Frozen-source cancellation for interval heat

Freezing the force at the observation time separates the Laplacian
of the causal heat response into a constant-source contribution and
an integral of temporal differences. In the period-two Fourier
representation, the Laplacian heat multiplier maps `L²` data to an
absolutely summable mode series with a bound of order
`elapsed^(-4/3)`. The proof uses the summable
`|k|^(-4/3)` weight and Cauchy–Schwarz.

With a half-Hölder force this multiplier estimate gives an integrable
`elapsed^(-5/6)` majorant for the frozen remainder. The construction
here records the exact modal cancellation and the spatial smoothing
estimate. Classical regularity additionally uses the inverse
Fourier representation of the frozen term and the time derivative.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval lp

namespace Coelestis.Microstructure

local notation "heatDecay" => fun ell : ℝ => fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2

private theorem interval_fourier_continuous (k : ℤ) : Continuous
    (fun v : AllenCahnIntervalL2 => allenCahnIntervalFourier v k) := by
  let c : AllenCahnIntervalL2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp
      AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap
  exact c.continuous

private theorem fractional_heat_multiplier_le (decay elapsed : ℝ)
    (hDecay : 0 ≤ decay) (hElapsed : 0 < elapsed) :
    decay * Real.exp (-decay * elapsed) ≤
      (2 / elapsed ^ (4 / 3 : ℝ)) * decay ^ (-(1 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le hDecay with rfl | hDecay'
  · simp
  let y := decay * elapsed
  have hy : 0 < y := mul_pos hDecay' hElapsed
  have hY : y ^ (4 / 3 : ℝ) * Real.exp (-y) ≤ 2 := by
    by_cases hyOne : y ≤ 1
    · have hp : y ^ (4 / 3 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow hy.le hyOne (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)
      exact (mul_le_mul hp he (Real.exp_pos _).le zero_le_one).trans (by norm_num)
    · have hp : y ^ (4 / 3 : ℝ) ≤ y ^ 2 := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hyOne) (by norm_num)
      have he : y ^ 2 ≤ 2 * Real.exp y := by
        have h := Real.pow_div_factorial_le_exp (x := y) hy.le 2
        norm_num at h
        linarith only [h]
      calc
        _ ≤ y ^ 2 * Real.exp (-y) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ ≤ (2 * Real.exp y) * Real.exp (-y) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hPos : 0 < elapsed ^ (4 / 3 : ℝ) * decay ^ (1 / 3 : ℝ) := by positivity
  have hPow : decay ^ (4 / 3 : ℝ) = decay * decay ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hDecay', Real.rpow_one]
  have hMain : decay * Real.exp (-decay * elapsed) ≤
      2 / (elapsed ^ (4 / 3 : ℝ) * decay ^ (1 / 3 : ℝ)) := by
    apply (le_div_iff₀ hPos).mpr
    calc
      _ = y ^ (4 / 3 : ℝ) * Real.exp (-y) := by
        unfold y
        rw [Real.mul_rpow hDecay'.le hElapsed.le, hPow, neg_mul]
        ring
      _ ≤ _ := hY
  calc
    _ ≤ 2 / (elapsed ^ (4 / 3 : ℝ) * decay ^ (1 / 3 : ℝ)) := hMain
    _ = _ := by
      rw [Real.rpow_neg hDecay'.le]
      have hElapsedPow : elapsed ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hElapsed _).ne'
      have hDecayPow : decay ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDecay' _).ne'
      field_simp [hElapsedPow, hDecayPow]

private theorem interval_heat_weight_summable (ell : ℝ) (hEll : 0 < ell) :
    Memℓp (fun k : ℤ => ((heatDecay ell k ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) 2 := by
  let ρ := Real.pi / ell
  have hρ : 0 ≤ ρ := div_nonneg Real.pi_pos.le hEll.le
  have hEq (k : ℤ) : ‖((heatDecay ell k ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)‖ ^ (2 : ℝ) =
      |(k : ℝ)| ^ (-(4 / 3 : ℝ)) * ρ ^ (-(4 / 3 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _),
      ← Real.rpow_mul (sq_nonneg _)]
    rw [show -(1 / 3 : ℝ) * 2 = -(2 / 3 : ℝ) by norm_num]
    rw [show ((k : ℝ) * Real.pi / ell) ^ 2 = (|(k : ℝ)| * ρ) ^ (2 : ℝ) by
      rw [Real.rpow_two, mul_pow, sq_abs]
      dsimp only [ρ]
      ring]
    rw [← Real.rpow_mul (mul_nonneg (abs_nonneg _) hρ),
      show 2 * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num, Real.mul_rpow (abs_nonneg _) hρ]
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, hEq]
  exact (Real.summable_abs_int_rpow (b := (4 / 3 : ℝ)) (by norm_num)).mul_right _

set_option maxHeartbeats 1000000 in
/-- Freezing the source at time `t` gives the exact cancellation
formula for the positive Laplacian multiplier applied to the response. -/
theorem allenCahn_interval_duhamel_frozen_mode (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    let decay := heatDecay ell k
    (decay : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k =
      (1 - (Real.exp (-decay * t) : ℂ)) * allenCahnIntervalFourier (g t) k +
        ∫ s in 0..t, (decay : ℂ) * (Real.exp (-decay * (t - s)) : ℂ) *
          (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k) := by
  let decay := heatDecay ell k
  let c := fun s : ℝ => allenCahnIntervalFourier (g s) k
  let w := fun s : ℝ => decay * Real.exp (-decay * (t - s))
  have hc : Continuous c := (interval_fourier_continuous k).comp hg
  have hw : Continuous w := by unfold w; fun_prop
  have hWDeriv (s : ℝ) :
      HasDerivAt (fun r : ℝ => Real.exp (-decay * (t - r))) (w s) s := by
    have hAffine : HasDerivAt (fun r : ℝ => -decay * (t - r)) decay s := by
      simpa using (((hasDerivAt_id' s).const_sub t).const_mul (-decay))
    exact hAffine.exp.congr_deriv (mul_comm _ _)
  have hKernelReal : (∫ s in (0 : ℝ)..t, w s) = 1 - Real.exp (-decay * t) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hWDeriv s)
      (hw.intervalIntegrable 0 t)
    simpa only [sub_self, mul_zero, Real.exp_zero, sub_zero] using h
  let W := fun s : ℝ => (w s : ℂ)
  have hW : Continuous W := Complex.continuous_ofReal.comp hw
  have hKernel : (∫ s in (0 : ℝ)..t, W s) = 1 - (Real.exp (-decay * t) : ℂ) := by
    have hwInt : IntervalIntegrable w volume 0 t := hw.intervalIntegrable 0 t
    have h := Complex.ofRealCLM.intervalIntegral_comp_comm hwInt
    change (∫ s in (0 : ℝ)..t, W s) = (((∫ s in (0 : ℝ)..t, w s) : ℝ) : ℂ) at h
    rw [hKernelReal] at h
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h
  have hSplit : (∫ s in (0 : ℝ)..t, W s * c s) =
      (∫ s in (0 : ℝ)..t, W s) * c t + ∫ s in (0 : ℝ)..t, W s * (c s - c t) := by
    have hLeft : IntervalIntegrable (fun s => W s * c t) volume 0 t :=
      (hW.mul continuous_const).intervalIntegrable 0 t
    have hRight : IntervalIntegrable (fun s => W s * (c s - c t)) volume 0 t :=
      (hW.mul (hc.sub continuous_const)).intervalIntegrable 0 t
    have hAdd : (∫ s in (0 : ℝ)..t, W s * c t + W s * (c s - c t)) =
        (∫ s in (0 : ℝ)..t, W s * c t) + (∫ s in (0 : ℝ)..t, W s * (c s - c t)) :=
      intervalIntegral.integral_add hLeft hRight
    rw [← intervalIntegral.integral_mul_const, ← hAdd]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring
  change (decay : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k = _
  rw [allenCahn_interval_duhamel_mode ell t ht g hg k, ← intervalIntegral.integral_const_mul]
  change (∫ s in (0 : ℝ)..t, (decay : ℂ) * ((Real.exp (-decay * (t - s)) : ℂ) * c s)) = _
  simp_rw [← mul_assoc, ← Complex.ofReal_mul]
  change (∫ s in (0 : ℝ)..t, W s * c s) =
    (1 - (Real.exp (-decay * t) : ℂ)) * c t + ∫ s in (0 : ℝ)..t, W s * (c s - c t)
  rw [hSplit, hKernel]

set_option maxHeartbeats 1000000 in
/-- Laplacian-damped Fourier coordinates are absolutely summable.
The smoothing loses a power `4/3` of the positive elapsed time. -/
theorem allenCahn_interval_heat_laplacian_sum_le (ell : ℝ) (hEll : 0 < ell) :
    ∃ K ≥ 0, ∀ elapsed > 0, ∀ f : AllenCahnIntervalL2,
      let a : ℤ → ℝ := fun k =>
        heatDecay ell k * Real.exp (-heatDecay ell k * elapsed) * ‖allenCahnIntervalFourier f k‖
      Summable a ∧ ∑' k, a k ≤ K / elapsed ^ (4 / 3 : ℝ) * ‖f‖ := by
  let w : ℓ²(ℤ, ℂ) := ⟨_, interval_heat_weight_summable ell hEll⟩
  refine ⟨2 * ‖w‖, by positivity, ?_⟩
  intro elapsed hElapsed f
  let A := fun k : ℤ =>
    heatDecay ell k * Real.exp (-heatDecay ell k * elapsed) * ‖allenCahnIntervalFourier f k‖
  let B := fun k : ℤ => ‖w k‖ * ‖AddCircle.fourierBasis.repr f k‖
  let C := 2 / elapsed ^ (4 / 3 : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hConj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  obtain ⟨hBSum, hBLe⟩ := lp.tsum_mul_le_mul_norm hConj w (AddCircle.fourierBasis.repr f)
  have hAMajor (k : ℤ) : A k ≤ C * B k := by
    have hWeight : ‖w k‖ = heatDecay ell k ^ (-(1 / 3 : ℝ)) := by
      change ‖((heatDecay ell k ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    change heatDecay ell k * Real.exp (-heatDecay ell k * elapsed) *
        ‖allenCahnIntervalFourier f k‖ ≤ C * (‖w k‖ * ‖allenCahnIntervalFourier f k‖)
    rw [hWeight, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fractional_heat_multiplier_le _ _ (sq_nonneg _) hElapsed)
      (norm_nonneg _)
  have hASum : Summable A :=
    (hBSum.mul_left C).of_nonneg_of_le (fun k => by unfold A; positivity) hAMajor
  change Summable A ∧ ∑' k, A k ≤ _
  refine ⟨hASum, ?_⟩
  calc
    _ ≤ ∑' k, C * B k := hASum.tsum_le_tsum hAMajor (hBSum.mul_left C)
    _ = C * ∑' k, B k := tsum_mul_left
    _ ≤ C * (‖w‖ * ‖AddCircle.fourierBasis.repr f‖) := mul_le_mul_of_nonneg_left hBLe hC
    _ = _ := by rw [AddCircle.fourierBasis.repr.norm_map]; dsimp only [C]; ring

end Coelestis.Microstructure
