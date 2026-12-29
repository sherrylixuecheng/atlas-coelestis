import Coelestis.Microstructure.AllenCahnIntervalFrozenSource
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Integrable frozen-source remainder

For a temporal half-Hölder force, the difference with its value at the
observation time gains a square root of elapsed time. Combined with
the Laplacian heat-mode estimate, this gives an integrable
`elapsed^(-5/6)` bound. Integrating finite Fourier sums and then
passing to their monotone bound shows that the frozen-source
remainder has absolutely summable Fourier coefficients.

The result gives a fixed-time continuous Fourier representative for
the remainder by the absolute summability criterion. Joint
continuity of that representative and classical derivative
identification require additional arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

open private interval_fourier_continuous from Coelestis.Microstructure.AllenCahnIntervalFrozenSource

set_option maxHeartbeats 1400000 in
/-- A half-Hölder force in Fourier `L²` has an absolutely summable
frozen-source remainder after applying the positive Laplacian. -/
theorem allenCahn_interval_frozen_remainder_sum_le (ell T B : ℝ) (hEll : 0 < ell) (hB : 0 ≤ B)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖g s - g t‖ ≤ B * Real.sqrt (t - s)) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T,
      let remainder : ℤ → ℂ := fun k =>
        let decay := ((k : ℝ) * Real.pi / ell) ^ 2
        ∫ s in 0..t, (decay : ℂ) * (Real.exp (-decay * (t - s)) : ℂ) *
          (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k)
      Summable (fun k => ‖remainder k‖) ∧
        (∑' k, ‖remainder k‖) ≤ 6 * K * B * t ^ (1 / 6 : ℝ) := by
  obtain ⟨K, hK, hSmooth⟩ := allenCahn_interval_heat_laplacian_sum_le ell hEll
  refine ⟨K, hK, ?_⟩
  intro t ht
  let decay := fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2
  let F := fun (k : ℤ) (s : ℝ) => (decay k : ℂ) * (Real.exp (-decay k * (t - s)) : ℂ) *
    (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k)
  let G := fun s : ℝ => K * B * (t - s) ^ (-(5 / 6 : ℝ))
  have hF (k : ℤ) : Continuous (F k) := by
    have hExp : Continuous (fun s : ℝ => Real.exp (-decay k * (t - s))) := by fun_prop
    have hc : Continuous (fun s : ℝ => allenCahnIntervalFourier (g s) k) :=
      (interval_fourier_continuous k).comp hg
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hExp)).mul (hc.sub continuous_const)
  have hPoint (s : ℝ) (hs : s ∈ Ioo 0 t) (J : Finset ℤ) : ∑ k ∈ J, ‖F k s‖ ≤ G s := by
    let τ := t - s
    have hτ : 0 < τ := sub_pos.mpr hs.2
    obtain ⟨hSummable, hTSum⟩ := hSmooth τ hτ (g s - g t)
    have hTerm (k : ℤ) : ‖F k s‖ =
        decay k * Real.exp (-decay k * τ) * ‖allenCahnIntervalFourier (g s - g t) k‖ := by
      have hSub : allenCahnIntervalFourier (g s - g t) k =
        allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k := by
        simp [allenCahnIntervalFourier, map_sub]
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ decay k from sq_nonneg _), abs_of_pos (Real.exp_pos _), hSub, τ]
    calc
      (∑ k ∈ J, ‖F k s‖) = ∑ k ∈ J,
          decay k * Real.exp (-decay k * τ) * ‖allenCahnIntervalFourier (g s - g t) k‖ :=
        Finset.sum_congr rfl fun k _ => hTerm k
      _ ≤ ∑' k, decay k * Real.exp (-decay k * τ) * ‖allenCahnIntervalFourier (g s - g t) k‖ :=
        hSummable.sum_le_tsum J (fun _ _ => by unfold decay; positivity)
      _ ≤ K / τ ^ (4 / 3 : ℝ) * ‖g s - g t‖ := hTSum
      _ ≤ K / τ ^ (4 / 3 : ℝ) * (B * Real.sqrt τ) := mul_le_mul_of_nonneg_left
        (hHolder s ⟨hs.1.le, hs.2.le.trans ht.2⟩ t ht hs.2.le) (by positivity)
      _ = G s := by
        change K / τ ^ (4 / 3 : ℝ) * (B * Real.sqrt τ) =
          K * B * τ ^ (-(5 / 6 : ℝ))
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hτ.le,
          show -(5 / 6 : ℝ) = -(4 / 3 : ℝ) + 1 / 2 by norm_num,
          Real.rpow_add hτ]
        ring
  have hPower : IntervalIntegrable (fun s : ℝ => s ^ (-(5 / 6 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hG : IntervalIntegrable G volume 0 t := by
    have hShift : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(5 / 6 : ℝ))) volume 0 t :=
      by simpa only [sub_self, sub_zero] using hPower.symm.comp_sub_left t
    exact hShift.const_mul (K * B)
  have hIntegral : (∫ s in (0 : ℝ)..t, G s) = 6 * K * B * t ^ (1 / 6 : ℝ) := by
    have hShift : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(5 / 6 : ℝ))) =
        ∫ s in (0 : ℝ)..t, s ^ (-(5 / 6 : ℝ)) := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (f := fun s : ℝ => s ^ (-(5 / 6 : ℝ)))
          (a := 0) (b := t) t)
    unfold G
    rw [intervalIntegral.integral_const_mul, hShift, integral_rpow (Or.inl (by norm_num)),
      show -(5 / 6 : ℝ) + 1 = 1 / 6 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    ring
  let R := fun k : ℤ => ‖∫ s in (0 : ℝ)..t, F k s‖
  have hFinite (J : Finset ℤ) : ∑ k ∈ J, R k ≤ 6 * K * B * t ^ (1 / 6 : ℝ) := by
    have hNormInt (k : ℤ) : IntervalIntegrable (fun s => ‖F k s‖) volume 0 t :=
      ((hF k).norm).intervalIntegrable 0 t
    calc
      _ ≤ ∑ k ∈ J, ∫ s in (0 : ℝ)..t, ‖F k s‖ :=
        Finset.sum_le_sum fun _ _ => intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ J, ‖F k s‖ :=
        (intervalIntegral.integral_finsetSum (fun k _ => hNormInt k)).symm
      _ ≤ ∫ s in (0 : ℝ)..t, G s := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1 _ hG (fun s hs => hPoint s hs J)
        have hC : Continuous (fun s => ∑ k ∈ J, ‖F k s‖) :=
          continuous_finsetSum _ (fun k _ => (hF k).norm)
        exact hC.intervalIntegrable 0 t
      _ = _ := hIntegral
  change Summable R ∧ ∑' k, R k ≤ _
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hFinite,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hFinite⟩

end Coelestis.Microstructure
