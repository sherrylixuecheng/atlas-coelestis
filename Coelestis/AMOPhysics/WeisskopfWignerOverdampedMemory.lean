import Coelestis.AMOPhysics.WeisskopfWignerExponentialMemory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# AM-07 · Overdamped amplitude for a single exponential memory kernel

In the real resonant memory model, let `p < q` be positive decay rates.
The memory rate is `p+q` and the amplitude-to-lag coupling is `pq/(p+q)`.
The distinct roots give a two-exponential trajectory. For positive time
the lag is positive and the amplitude strictly decreases while remaining
positive. Multiplication by `exp(pt)` extracts its nonzero slow-mode
coefficient. The result concerns the single exponential kernel.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The real normalized resonant amplitude for distinct decay rates. -/
noncomputable def weisskopfWignerOverdampedAmplitude (p q t : ℝ) : ℝ :=
  (q * Real.exp (-p * t) - p * Real.exp (-q * t)) / (q - p)

/-- The causal-memory lag along the overdamped trajectory. -/
noncomputable def weisskopfWignerOverdampedLag (p q t : ℝ) : ℝ :=
  (p + q) * (Real.exp (-p * t) - Real.exp (-q * t)) / (q - p)

/-- The explicit trajectory realizes the initial-value equations and the
normalized causal exponential convolution. -/
theorem weisskopfWigner_overdamped_solves (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    weisskopfWignerOverdampedAmplitude p q 0 = 1 ∧
      weisskopfWignerOverdampedLag p q 0 = 0 ∧
      (∀ t : ℝ,
        HasDerivAt (weisskopfWignerOverdampedAmplitude p q)
          (-(p * q / (p + q)) * weisskopfWignerOverdampedLag p q t) t ∧
        HasDerivAt (weisskopfWignerOverdampedLag p q)
          ((p + q) * (weisskopfWignerOverdampedAmplitude p q t -
            weisskopfWignerOverdampedLag p q t)) t) ∧
      ∀ t ≥ 0, weisskopfWignerOverdampedLag p q t =
        ∫ s in (0 : ℝ)..t, (p + q) * Real.exp (-(p + q) * (t - s)) *
          weisskopfWignerOverdampedAmplitude p q s := by
  have hGap : 0 < q - p := sub_pos.mpr hpq
  have hRates : 0 < p + q := add_pos hp (hp.trans hpq)
  have hC0 : weisskopfWignerOverdampedAmplitude p q 0 = 1 := by
    simp [weisskopfWignerOverdampedAmplitude, hGap.ne']
  have hZ0 : weisskopfWignerOverdampedLag p q 0 = 0 := by
    simp [weisskopfWignerOverdampedLag]
  have hDerivatives (t : ℝ) :
      HasDerivAt (weisskopfWignerOverdampedAmplitude p q)
        (-(p * q / (p + q)) * weisskopfWignerOverdampedLag p q t) t ∧
      HasDerivAt (weisskopfWignerOverdampedLag p q)
        ((p + q) * (weisskopfWignerOverdampedAmplitude p q t -
          weisskopfWignerOverdampedLag p q t)) t := by
    have hP := (((hasDerivAt_id' t).const_mul (-p)).exp)
    have hQ := (((hasDerivAt_id' t).const_mul (-q)).exp)
    constructor
    · apply (((hP.const_mul q).sub (hQ.const_mul p)).div_const (q - p)).congr_deriv
      simp only [weisskopfWignerOverdampedLag, mul_one]
      field_simp [hGap.ne', hRates.ne'] <;> ring
    · apply (((hP.sub hQ).const_mul (p + q)).div_const (q - p)).congr_deriv
      simp only [weisskopfWignerOverdampedAmplitude, weisskopfWignerOverdampedLag, mul_one]
      field_simp [hGap.ne'] <;> ring
  refine ⟨hC0, hZ0, hDerivatives, ?_⟩
  intro t ht
  exact weisskopfWigner_exponential_memory_lag (p + q) t
    (weisskopfWignerOverdampedAmplitude p q) (weisskopfWignerOverdampedLag p q)
    (continuous_iff_continuousAt.mpr fun s => (hDerivatives s).1.continuousAt).continuousOn
    (fun s _ => (hDerivatives s).2) hZ0 t ⟨ht, le_rfl⟩

/-- The amplitude stays positive and strictly decreases on the whole
forward trajectory. -/
theorem weisskopfWigner_overdamped_positive_decreasing (p q : ℝ)
    (hp : 0 < p) (hpq : p < q) :
    (∀ t ≥ 0, 0 < weisskopfWignerOverdampedAmplitude p q t) ∧
      StrictAntiOn (weisskopfWignerOverdampedAmplitude p q) (Ici 0) := by
  have hGap : 0 < q - p := sub_pos.mpr hpq
  have hq := hp.trans hpq
  have hRates := add_pos hp hq
  have hPositive (t : ℝ) (ht : 0 ≤ t) : 0 < weisskopfWignerOverdampedAmplitude p q t := by
    have hExps : Real.exp (-q * t) ≤ Real.exp (-p * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hpq.le) ht)
    have hWeighted := mul_le_mul_of_nonneg_left hExps hp.le
    have hMargin := mul_pos hGap (Real.exp_pos (-p * t))
    unfold weisskopfWignerOverdampedAmplitude
    exact div_pos (by nlinarith only [hWeighted, hMargin]) hGap
  refine ⟨hPositive, ?_⟩
  have hDerivatives := (weisskopfWigner_overdamped_solves p q hp hpq).2.2.1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (hDerivatives t).1.continuousAt.continuousWithinAt)
  intro t ht
  have ht' : 0 < t := by
    rw [interior_Ici] at ht
    exact ht
  have hExps : Real.exp (-q * t) < Real.exp (-p * t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hpq) ht')
  have hLag : 0 < weisskopfWignerOverdampedLag p q t := by
    unfold weisskopfWignerOverdampedLag
    exact div_pos (mul_pos hRates (sub_pos.mpr hExps)) hGap
  rw [(hDerivatives t).1.deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (mul_pos hp hq) hRates)) hLag

/-- The slow exponent and its coefficient determine the asymptotic amplitude. -/
theorem weisskopfWigner_overdamped_slow_coefficient (p q : ℝ) (hpq : p < q) :
    Tendsto (fun t : ℝ => Real.exp (p * t) * weisskopfWignerOverdampedAmplitude p q t)
      atTop (𝓝 (q / (q - p))) := by
  have hExp : Tendsto (fun t : ℝ => Real.exp ((p - q) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hpq))
  have hNormalized (t : ℝ) :
      Real.exp (p * t) * weisskopfWignerOverdampedAmplitude p q t =
        (q - p * Real.exp ((p - q) * t)) / (q - p) := by
    have hSelf : Real.exp (p * t) * Real.exp (-p * t) = 1 := by
      rw [← Real.exp_add, show p * t + -p * t = 0 by ring, Real.exp_zero]
    have hCross : Real.exp (p * t) * Real.exp (-q * t) = Real.exp ((p - q) * t) := by
      rw [← Real.exp_add, show p * t + -q * t = (p - q) * t by ring]
    unfold weisskopfWignerOverdampedAmplitude
    rw [← mul_div_assoc, mul_sub]
    rw [show Real.exp (p * t) * (q * Real.exp (-p * t)) =
      q * (Real.exp (p * t) * Real.exp (-p * t)) by ring,
      show Real.exp (p * t) * (p * Real.exp (-q * t)) =
        p * (Real.exp (p * t) * Real.exp (-q * t)) by ring, hSelf, hCross, mul_one]
  simp_rw [hNormalized]
  simpa only [mul_zero, sub_zero] using ((hExp.const_mul p).const_sub q).div_const (q - p)

end Coelestis.AMOPhysics
