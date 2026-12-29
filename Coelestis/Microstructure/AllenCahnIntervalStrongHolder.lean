import Coelestis.Microstructure.AllenCahnIntervalTemporalHolder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Three-quarter time Hölder regularity of the interval heat response

The delayed heat increment has both a uniform bound and a bound by
increment length divided by elapsed time. Their interpolation gives an
integrable power of elapsed time. The resulting three-quarter
time Hölder estimate is strong enough for a summable spatial Fourier
majorant in the frozen-source argument. The constant may depend on the
time interval and the source bound.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

open private interval_heat_norm_le interval_heat_history_continuous from
  Coelestis.Microstructure.AllenCahnIntervalDuhamel
open private norm_interval_le_from_closed from Coelestis.Microstructure.AllenCahnIntervalTemporalHolder

set_option maxHeartbeats 1400000 in
/-- A bounded continuous force gives a Fourier (L^2) causal response
with time Hölder exponent three quarters. -/
theorem allenCahn_interval_duhamel_three_quarter_holder (ell T C : ℝ)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hC : 0 ≤ C)
    (hBound : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ C) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s‖ ≤
        9 * C * T ^ (1 / 4 : ℝ) * (t - s) ^ (3 / 4 : ℝ) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hStrict
  · simp only [sub_self, norm_zero, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
      mul_zero, le_rfl]
  let δ := t - s
  let H := fun (x u : ℝ) => allenCahnIntervalHeat ell (x - u) (g u)
  let A := fun u => H t u - H s u
  let M := 2 * C * δ ^ (3 / 4 : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hStrict
  have hH (x : ℝ) : Continuous (H x) := interval_heat_history_continuous ell x g hg
  have hA : Continuous A := (hH t).sub (hH s)
  have hHeat (x u : ℝ) (hu : u ∈ Icc 0 T) : ‖H x u‖ ≤ C :=
    (interval_heat_norm_le _ _ _).trans (hBound u hu)
  have hPoint (u : ℝ) (hu : u ∈ Ioo 0 s) : ‖A u‖ ≤ M * (s - u) ^ (-(3 / 4 : ℝ)) := by
    have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans hs.2⟩
    have hτ : 0 < s - u := sub_pos.mpr hu.2
    let x := δ / (s - u)
    have hx : 0 < x := div_pos hδ hτ
    have hRatio : ‖A u‖ ≤ x * C := by
      have hAdvance := allenCahn_interval_heat_time_increment_le ell (s - u) δ hτ hδ.le (g u)
      have hTime : s - u + δ = t - u := by dsimp [δ]; ring
      rw [hTime] at hAdvance
      exact hAdvance.trans (mul_le_mul_of_nonneg_left (hBound u huT) hx.le)
    have hCoarse : ‖A u‖ ≤ 2 * C := by
      calc
        ‖A u‖ ≤ ‖H t u‖ + ‖H s u‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hHeat t u huT) (hHeat s u huT)
        _ = 2 * C := by ring
    have hInterp : ‖A u‖ ≤ (2 * C) * x ^ (3 / 4 : ℝ) := by
      rcases le_total x 1 with hxSmall | hxLarge
      · have hPow : x ≤ x ^ (3 / 4 : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hx hxSmall (by norm_num : (3 / 4 : ℝ) ≤ 1)
        exact hRatio.trans (calc
          x * C ≤ x ^ (3 / 4 : ℝ) * C := mul_le_mul_of_nonneg_right hPow hC
          _ ≤ (2 * C) * x ^ (3 / 4 : ℝ) := by
            rw [mul_comm (2 * C)]
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx.le _))
      · have hPow := Real.one_le_rpow hxLarge (by norm_num : 0 ≤ (3 / 4 : ℝ))
        exact hCoarse.trans (le_mul_of_one_le_right (by positivity) hPow)
    dsimp only [M, x] at *
    rw [Real.div_rpow hδ.le hτ.le, div_eq_mul_inv, ← Real.rpow_neg hτ.le] at hInterp
    simpa only [mul_assoc] using hInterp
  have hPower : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 4 : ℝ))) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hDom : IntervalIntegrable (fun u : ℝ => M * (s - u) ^ (-(3 / 4 : ℝ))) volume 0 s := by
    have hShift : IntervalIntegrable (fun u : ℝ => (s - u) ^ (-(3 / 4 : ℝ))) volume 0 s := by
      simpa only [sub_self, sub_zero] using hPower.symm.comp_sub_left s
    exact hShift.const_mul M
  have hOld : ‖∫ u in (0 : ℝ)..s, A u‖ ≤ 4 * M * s ^ (1 / 4 : ℝ) := by
    have hShift : (∫ u in (0 : ℝ)..s, (s - u) ^ (-(3 / 4 : ℝ))) =
        ∫ u in (0 : ℝ)..s, u ^ (-(3 / 4 : ℝ)) := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(3 / 4 : ℝ)))
          (a := 0) (b := s) s
    calc
      _ ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ u in (0 : ℝ)..s, M * (s - u) ^ (-(3 / 4 : ℝ)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hs.1 (hA.norm.intervalIntegrable 0 s) hDom hPoint
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, hShift, integral_rpow (Or.inl (by norm_num)),
          show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
        ring
  have hNew : ‖∫ u in s..t, H t u‖ ≤ C * δ := norm_interval_le_from_closed s t C hst (H t)
    (fun u hu => hHeat t u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
  have hSplit : allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s =
      (∫ u in (0 : ℝ)..s, A u) + ∫ u in s..t, H t u := by
    change (∫ u in (0 : ℝ)..t, H t u) - (∫ u in (0 : ℝ)..s, H s u) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hH t).intervalIntegrable 0 s) ((hH t).intervalIntegrable s t)]
    rw [show (∫ u in (0 : ℝ)..s, A u) = (∫ u in (0 : ℝ)..s, H t u) - ∫ u in (0 : ℝ)..s, H s u
      from intervalIntegral.integral_sub ((hH t).intervalIntegrable 0 s) ((hH s).intervalIntegrable 0 s)]
    abel
  have hPowS : s ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hs.1 hs.2 (by norm_num)
  have hPowδ : δ ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hδ.le
    (by dsimp [δ]; linarith only [ht.2, hs.1]) (by norm_num)
  have hDelta : δ = δ ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hδ, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  rw [hSplit]
  change _ ≤ 9 * C * T ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)
  calc
    _ ≤ ‖∫ u in (0 : ℝ)..s, A u‖ + ‖∫ u in s..t, H t u‖ := norm_add_le _ _
    _ ≤ 4 * M * s ^ (1 / 4 : ℝ) + C * δ := add_le_add hOld hNew
    _ ≤ 4 * M * T ^ (1 / 4 : ℝ) + C * (T ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hPowS (by dsimp [M]; positivity))
      calc
        C * δ = C * (δ ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) := congrArg (fun u => C * u) hDelta
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPowδ (Real.rpow_nonneg hδ.le _)) hC
    _ = _ := by dsimp [M]; ring

end Coelestis.Microstructure
