import Coelestis.Microstructure.AllenCahnIntervalDuhamel
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Temporal Hölder estimate for the forced heat response

For a positive elapsed heat time, the increment of a damped mode is
bounded by the increment length divided by the elapsed time. The same
operator bound holds in Fourier `L²`. Split the earlier part of the
causal integral one square root of the increment before its endpoint.
Use the operator bound on the older part and the ordinary contraction
bound on the near part. This gives temporal Hölder exponent one half
for bounded continuous forcing.

The estimate holds for all Fourier `L²` states. For the actual
annular mild solution, the Lipschitz constant of the clipped radial
force transfers this time regularity to the forcing history. A
frozen-source argument is still needed for classical derivatives.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

open private interval_heat_mode interval_heat_norm_le interval_heat_history_continuous from
  Coelestis.Microstructure.AllenCahnIntervalDuhamel

private theorem scalar_heat_time_increment_le (decay elapsed delta : ℝ)
    (hDecay : 0 ≤ decay) (hElapsed : 0 < elapsed) (hDelta : 0 ≤ delta) :
    |Real.exp (-decay * (elapsed + delta)) - Real.exp (-decay * elapsed)| ≤ delta / elapsed := by
  have hOne : Real.exp (-decay * delta) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDecay) hDelta)
  have hLin : 1 - Real.exp (-decay * delta) ≤ decay * delta := by
    linarith only [Real.add_one_le_exp (-decay * delta)]
  have hOld : (decay * elapsed) * Real.exp (-decay * elapsed) ≤ 1 := calc
    _ ≤ Real.exp (decay * elapsed) * Real.exp (-decay * elapsed) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (decay * elapsed)])
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show decay * elapsed + -decay * elapsed = 0 by ring, Real.exp_zero]
  rw [show -decay * (elapsed + delta) = -decay * elapsed + -decay * delta by ring, Real.exp_add]
  rw [show Real.exp (-decay * elapsed) * Real.exp (-decay * delta) -
      Real.exp (-decay * elapsed) = -(Real.exp (-decay * elapsed) *
        (1 - Real.exp (-decay * delta))) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hOne))]
  calc
    _ ≤ Real.exp (-decay * elapsed) * (decay * delta) := mul_le_mul_of_nonneg_left hLin (Real.exp_pos _).le
    _ = (delta / elapsed) * ((decay * elapsed) * Real.exp (-decay * elapsed)) := by
      field_simp [hElapsed.ne']
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg hDelta hElapsed.le) hOld

set_option maxHeartbeats 1000000 in
/-- After positive elapsed heat time, a further time increment is
bounded in operator norm by its length divided by the elapsed time. -/
theorem allenCahn_interval_heat_time_increment_le (ell elapsed delta : ℝ)
    (hElapsed : 0 < elapsed) (hDelta : 0 ≤ delta) (v : AllenCahnIntervalL2) :
    ‖allenCahnIntervalHeat ell (elapsed + delta) v - allenCahnIntervalHeat ell elapsed v‖ ≤
      (delta / elapsed) * ‖v‖ := by
  let b : HilbertBasis ℤ ℂ AllenCahnIntervalL2 := AddCircle.fourierBasis
  let diff := allenCahnIntervalHeat ell (elapsed + delta) v - allenCahnIntervalHeat ell elapsed v
  let C := delta / elapsed
  have hC : 0 ≤ C := div_nonneg hDelta hElapsed.le
  have hCoeff (k : ℤ) : ‖b.repr diff k‖ ≤ C * ‖b.repr v k‖ := by
    let decay := ((k : ℝ) * Real.pi / ell) ^ 2
    let u := allenCahnIntervalHeat ell (elapsed + delta) v
    let w := allenCahnIntervalHeat ell elapsed v
    have hSub : b.repr diff k = allenCahnIntervalFourier u k - allenCahnIntervalFourier w k := by
      simp [b, diff, u, w, allenCahnIntervalFourier, map_sub]
    have hU : allenCahnIntervalFourier u k = (Real.exp (-decay * (elapsed + delta)) : ℂ) * b.repr v k := by
      change allenCahnIntervalFourier (allenCahnIntervalHeat ell (elapsed + delta) v) k = _
      rw [interval_heat_mode, Real.coe_toNNReal _ (add_nonneg hElapsed.le hDelta)]
      rfl
    have hW : allenCahnIntervalFourier w k = (Real.exp (-decay * elapsed) : ℂ) * b.repr v k := by
      change allenCahnIntervalFourier (allenCahnIntervalHeat ell elapsed v) k = _
      rw [interval_heat_mode, Real.coe_toNNReal _ hElapsed.le]
      rfl
    rw [hSub, hU, hW, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (scalar_heat_time_increment_le decay elapsed delta (sq_nonneg _)
      hElapsed hDelta) (norm_nonneg _)
  change ‖diff‖ ≤ C * ‖v‖
  calc
    _ = ‖b.repr diff‖ := (b.repr.norm_map diff).symm
    _ ≤ ‖(C : ℂ) • b.repr v‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro k
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hC]
      exact hCoeff k
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC, b.repr.norm_map]

private theorem norm_interval_le_from_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b C : ℝ) (hab : a ≤ b) (f : ℝ → E) (h : ∀ s ∈ Icc a b, ‖f s‖ ≤ C) :
    ‖∫ s in a..b, f s‖ ≤ C * (b - a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [uIoc_of_le hab] at hs
  exact h s ⟨hs.1.le, hs.2⟩

set_option maxHeartbeats 1400000 in
/-- On a compact nonnegative time interval, bounded continuous forcing
gives a one-half Hölder continuous causal response in Fourier `L²`. -/
theorem allenCahn_interval_duhamel_half_holder (ell T C : ℝ)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hC : 0 ≤ C)
    (hBound : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ C) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s‖ ≤
        C * (T + 2 + Real.sqrt T) * Real.sqrt (t - s) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp
  let d := Real.sqrt (t - s)
  let H := fun (time u : ℝ) => allenCahnIntervalHeat ell (time - u) (g u)
  let A := fun u => H t u - H s u
  have hd : 0 < d := Real.sqrt_pos.2 (sub_pos.mpr hst')
  have hSq : t - s = d * d := by
    rw [← pow_two]
    exact (Real.sq_sqrt (sub_nonneg.mpr hst)).symm
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hDTime : d ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith only [ht.2, hs.1])
  have hH (time : ℝ) : Continuous (H time) := interval_heat_history_continuous ell time g hg
  have hA : Continuous A := (hH t).sub (hH s)
  have hHeatBound (time u : ℝ) (hu : u ∈ Icc 0 T) : ‖H time u‖ ≤ C :=
    (interval_heat_norm_le _ _ _).trans (hBound u hu)
  have hNearBound (u : ℝ) (hu : u ∈ Icc 0 T) : ‖A u‖ ≤ 2 * C := calc
    _ ≤ ‖H t u‖ + ‖H s u‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hHeatBound t u hu) (hHeatBound s u hu)
    _ = _ := by ring
  have hOld : ‖∫ u in (0 : ℝ)..s, A u‖ ≤ C * (T + 2) * d := by
    by_cases hSmall : s ≤ d
    · have hNear := norm_interval_le_from_closed 0 s (2 * C) hs.1 A
        (fun u hu => hNearBound u ⟨hu.1, hu.2.trans hs.2⟩)
      calc
        _ ≤ 2 * C * s := by simpa only [sub_zero] using hNear
        _ ≤ 2 * C * d := mul_le_mul_of_nonneg_left hSmall (mul_nonneg (by norm_num) hC)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC hT]) hd.le
    · let r := s - d
      have hr0 : 0 ≤ r := sub_nonneg.mpr (le_of_not_ge hSmall)
      have hrs : r ≤ s := sub_le_self _ hd.le
      have hFarBound (u : ℝ) (hu : u ∈ Icc 0 r) : ‖A u‖ ≤ d * C := by
        have hSep : d ≤ s - u := by
          have hh := hu.2
          dsimp only [r] at hh
          linarith only [hh]
        have hElapsed : 0 < s - u := hd.trans_le hSep
        have hAdvance : ‖A u‖ ≤ ((t - s) / (s - u)) * ‖g u‖ := by
          change ‖allenCahnIntervalHeat ell (t - u) (g u) -
            allenCahnIntervalHeat ell (s - u) (g u)‖ ≤ _
          rw [show t - u = (s - u) + (t - s) by ring]
          exact allenCahn_interval_heat_time_increment_le ell (s - u) (t - s)
            hElapsed (sub_nonneg.mpr hst) (g u)
        have hRatio : (t - s) / (s - u) ≤ d := (div_le_iff₀ hElapsed).mpr (by
          rw [hSq]
          exact mul_le_mul_of_nonneg_left hSep hd.le)
        exact hAdvance.trans (mul_le_mul hRatio (hBound u ⟨hu.1, hu.2.trans (hrs.trans hs.2)⟩)
          (norm_nonneg _) hd.le)
      have hFar := norm_interval_le_from_closed 0 r (d * C) hr0 A hFarBound
      have hNear := norm_interval_le_from_closed r s (2 * C) hrs A
        (fun u hu => hNearBound u ⟨hr0.trans hu.1, hu.2.trans hs.2⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hA.intervalIntegrable 0 r) (hA.intervalIntegrable r s)]
      calc
        _ ≤ ‖∫ u in (0 : ℝ)..r, A u‖ + ‖∫ u in r..s, A u‖ := norm_add_le _ _
        _ ≤ (d * C) * (r - 0) + (2 * C) * (s - r) := add_le_add hFar hNear
        _ ≤ (d * C) * T + (2 * C) * d := by
          rw [sub_zero, show s - r = d by dsimp only [r]; ring]
          exact add_le_add (mul_le_mul_of_nonneg_left (hrs.trans hs.2) (mul_nonneg hd.le hC)) le_rfl
        _ = _ := by ring
  have hNew := norm_interval_le_from_closed s t C hst (H t)
    (fun u hu => hHeatBound t u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
  have hSplit : allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s =
      (∫ u in (0 : ℝ)..s, A u) + ∫ u in s..t, H t u := by
    change (∫ u in (0 : ℝ)..t, H t u) - (∫ u in (0 : ℝ)..s, H s u) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hH t).intervalIntegrable 0 s) ((hH t).intervalIntegrable s t)]
    rw [show (∫ u in (0 : ℝ)..s, A u) = (∫ u in (0 : ℝ)..s, H t u) - ∫ u in (0 : ℝ)..s, H s u
      from intervalIntegral.integral_sub ((hH t).intervalIntegrable 0 s) ((hH s).intervalIntegrable 0 s)]
    abel
  rw [hSplit]
  change _ ≤ C * (T + 2 + Real.sqrt T) * d
  calc
    _ ≤ ‖∫ u in (0 : ℝ)..s, A u‖ + ‖∫ u in s..t, H t u‖ := norm_add_le _ _
    _ ≤ C * (T + 2) * d + C * (t - s) := add_le_add hOld hNew
    _ ≤ C * (T + 2) * d + C * (Real.sqrt T * d) := by
      rw [hSq]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDTime hd.le) hC)
    _ = _ := by ring

end Coelestis.Microstructure
