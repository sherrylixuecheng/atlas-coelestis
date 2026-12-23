import Mathlib
import Coelestis.QuantumFieldTheory.HaarLocalGauge

/-!
# QF-139 · Local source removal for Haar-averaged observables (part of QF-29)

Allow the configuration space and source to change with volume. The
reference measure is invariant under the local site action. The logarithm
of the Gibbs tilt can be extensive; only its variation along one orbit
must tend uniformly to zero. Normalize the orbit weight by its value
at the base configuration before applying the cancellation of the site
average. The site average and Gibbs integrals require
the indicated integrability hypotheses. No finiteness of the site group
or infinite-volume Gibbs state construction is required.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

/-- Bound the normalized reweighted expectation by the local oscillation. -/
theorem haar_gauge_source_bound {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Ω] [MulAction G Ω] (ν : Measure G) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsFiniteMeasure μ] (L A : Ω → ℝ) (M δ : ℝ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hw : Integrable (fun x => Real.exp (L x)) μ)
    (hz : 0 < ∫ x, Real.exp (L x) ∂μ)
    (hj : Integrable (fun p : G × Ω => Real.exp (L (p.1 • p.2)) * A (p.1 • p.2)) (ν.prod μ))
    (hi : ∀ x, Integrable (fun g : G => A (g • x)) ν)
    (hc : ∀ x, (∫ g : G, A (g • x) ∂ν) = 0)
    (ha : ∀ x, |A x| ≤ M) (hd : 0 ≤ δ)
    (hl : ∀ (g : G) x, |L (g • x) - L x| ≤ δ) :
    |(∫ x, Real.exp (L x) * A x ∂μ) / (∫ x, Real.exp (L x) ∂μ)| ≤
      (Real.exp δ - 1) * M := by
  let w (x : Ω) := Real.exp (L x)
  let C := (Real.exp δ - 1) * M
  let Q (x : Ω) := ∫ g : G, w (g • x) * A (g • x) ∂ν
  have hExpSymm : 2 ≤ Real.exp δ + Real.exp (-δ) := by
    linarith only [Real.add_one_le_exp δ, Real.add_one_le_exp (-δ)]
  have hAverage : (∫ x, w x * A x ∂μ) = ∫ x, Q x ∂μ :=
    haar_localGauge_expectation_eq_average ν μ (fun x => w x * A x) hμ hj
  have hQInt : Integrable Q μ := hj.integral_prod_right
  have hOrbit : ∀ᵐ x ∂μ, |Q x| ≤ C * w x := by
    filter_upwards [hj.prod_left_ae] with x hx
    let q (g : G) := Real.exp (L (g • x) - L x)
    have hwPos : 0 < w x := Real.exp_pos _
    have hWeight (g : G) : w (g • x) = w x * q g := by
      unfold w q
      rw [← Real.exp_add]
      congr 1
      ring
    have hReg : Integrable (fun g : G => q g * A (g • x)) ν := by
      convert hx.const_mul (w x)⁻¹ using 1
      funext g
      change q g * A (g • x) = (w x)⁻¹ * (w (g • x) * A (g • x))
      rw [hWeight, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hwPos.ne', one_mul]
    have hCentered : Integrable (fun g : G => (q g - 1) * A (g • x)) ν := by
      simpa only [sub_mul, one_mul] using hReg.sub' (hi x)
    have hError (g : G) : |q g - 1| ≤ Real.exp δ - 1 := by
      have hRange := abs_le.mp (hl g x)
      have hLow : Real.exp (-δ) ≤ q g := Real.exp_le_exp.mpr hRange.1
      have hHigh : q g ≤ Real.exp δ := Real.exp_le_exp.mpr hRange.2
      exact abs_le.2 ⟨by linarith only [hLow, hExpSymm], by linarith only [hHigh]⟩
    have hDom (g : G) : |(q g - 1) * A (g • x)| ≤ C := by
      rw [abs_mul]
      exact mul_le_mul (hError g) (ha _) (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hd))
    have hCenteredBound : |∫ g : G, (q g - 1) * A (g • x) ∂ν| ≤ C := calc
      _ ≤ ∫ g : G, |(q g - 1) * A (g • x)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _g : G, C ∂ν := integral_mono hCentered.abs (integrable_const C) hDom
      _ = C := by simp
    have hCancel : Q x = w x * ∫ g : G, (q g - 1) * A (g • x) ∂ν := by
      simp_rw [sub_mul, one_mul]
      rw [integral_sub hReg (hi x), hc, sub_zero, ← integral_const_mul]
      unfold Q
      simp_rw [hWeight, mul_assoc]
    rw [hCancel, abs_mul, abs_of_pos hwPos, mul_comm C]
    exact mul_le_mul_of_nonneg_left hCenteredBound hwPos.le
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, hAverage, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hQInt.abs (hw.const_mul C) hOrbit)

/-- The bound is independent of volume, including along a simultaneous
thermodynamic and zero-source limit. -/
theorem haar_gauge_source_limit (expect δ : ℕ → ℝ) (M : ℝ)
    (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, |expect n| ≤ (Real.exp (δ n) - 1) * M) :
    Tendsto expect atTop (𝓝 0) := by
  have hContinuous : ContinuousAt (fun d : ℝ => (Real.exp d - 1) * M) 0 := by fun_prop
  have hControl : Tendsto (fun n => (Real.exp (δ n) - 1) * M) atTop (𝓝 0) := by
    change Tendsto ((fun d : ℝ => (Real.exp d - 1) * M) ∘ δ) atTop (𝓝 0)
    simpa only [Real.exp_zero, sub_self, zero_mul] using (hContinuous.tendsto.comp hd)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hControl ε hε] with n hn
  rw [Real.dist_eq, sub_zero]
  have hSmall : |(Real.exp (δ n) - 1) * M| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hn
  exact ((h n).trans (le_abs_self _)).trans_lt hSmall

end Coelestis.QuantumFieldTheory
