import Coelestis.SoftMatter.MaierSaupeFieldConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# PS-91 · Selection of the least positive Maier–Saupe fixed point

In the signed scalar model, the normalized isotropic quadrupole moment
vanishes and its second moment is 1/5. Differentiating the actual angular
Gibbs update at zero gives slope 1/(10b), where b is the inverse coupling
in the existing field equation. On the strong-coupling side b < 1/10 this
slope exceeds one. Each sufficiently small positive seed therefore grows
on its first step, and the order-preserving iteration converges by PS-90.
Every positive fixed point is an upper bound for such an orbit, so all
these seeds converge to the least positive fixed point.

This is a statement about the given signed uniaxial iteration. It makes
no free-energy minimizer or dynamical stability claim for the full
orientational model. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem maierSaupe_angular_tilt_derivative_zero (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) :
    HasDerivAt (fun x : ℝ => ∫ u in (-1 : ℝ)..1,
      Real.exp (x * maierSaupePolarOrder u) * w u / 2)
      (∫ u in (-1 : ℝ)..1, maierSaupePolarOrder u * w u / 2) 0 := by
  let f (x u : ℝ) := Real.exp (x * maierSaupePolarOrder u) * w u / 2
  have hP : ContDiff ℝ 1 maierSaupePolarOrder := by unfold maierSaupePolarOrder; fun_prop
  have hSmooth : ContDiff ℝ 1 f.uncurry := by
    unfold Function.uncurry f
    fun_prop
  have hParam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := f) (x₀ := (0 : ℝ)) (u := univ) (a := (-1 : ℝ)) (b := 1)
    univ_mem hSmooth.contDiffOn
  have hDeriv (u : ℝ) : HasDerivAt (fun x => f x u) (maierSaupePolarOrder u * w u / 2) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (maierSaupePolarOrder u)).exp).mul_const
      (w u)).div_const 2
    simpa only [f, id_eq, zero_mul, Real.exp_zero, one_mul] using h
  have hDerivativeIntegrable :
      IntervalIntegrable (fun u => fderiv ℝ (fun x => f x u) 0) volume (-1) 1 := by
    simp_rw [fun u => (hDeriv u).hasFDerivAt.fderiv]
    exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      ((hP.continuous.mul hw.continuous).div_const 2)).intervalIntegrable _ _
  have hResult := hParam.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hDerivativeIntegrable 1] at hResult
  simp_rw [fderiv_apply_one_eq_deriv, fun u => (hDeriv u).deriv] at hResult
  exact hResult

private theorem maierSaupe_selection_angular_integral (f : ℝ → ℝ) :
    (∫ u, f u ∂maierSaupeAngularMeasure) = ∫ u in (-1 : ℝ)..1, f u / 2 := by
  rw [maierSaupeAngularMeasure, integral_smul_measure, ENNReal.toReal_inv,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num [smul_eq_mul, div_eq_mul_inv, integral_mul_const]
  ring

/-- The actual angular Gibbs update fixes zero and has its isotropic slope
set by the second quadrupole moment. -/
theorem maierSaupe_field_update_isotropic_response (b : ℝ) (hb : 0 < b) :
    maierSaupeFieldUpdate b 0 = 0 ∧
      HasDerivAt (maierSaupeFieldUpdate b) (1 / (10 * b)) 0 := by
  let P := maierSaupePolarOrder
  let N (x : ℝ) := ∫ u in (-1 : ℝ)..1, Real.exp (x * P u) * P u / 2
  have hP : ContDiff ℝ 1 P := by unfold P maierSaupePolarOrder; fun_prop
  have hMean : (∫ u in (-1 : ℝ)..1, P u / 2) = 0 := maierSaupe_isotropic_moments.1
  have hVariance : (∫ u in (-1 : ℝ)..1, P u ^ 2 / 2) = 1 / 5 := maierSaupe_isotropic_moments.2.1
  have hN : HasDerivAt N (1 / 5) 0 := by
    have h := maierSaupe_angular_tilt_derivative_zero P hP
    change HasDerivAt N (∫ u in (-1 : ℝ)..1, P u * P u / 2) 0 at h
    simpa only [← pow_two, hVariance] using h
  have hZ : HasDerivAt maierSaupeAngularZ 0 0 := by
    have h := maierSaupe_angular_tilt_derivative_zero (fun _ => 1) contDiff_const
    change HasDerivAt (fun x => ∫ u in (-1 : ℝ)..1, Real.exp (x * P u) * 1 / 2)
      (∫ u in (-1 : ℝ)..1, P u * 1 / 2) 0 at h
    change HasDerivAt (fun x => ∫ u in (-1 : ℝ)..1, Real.exp (x * P u) / 2) 0 0
    simpa only [mul_one, hMean] using h
  have hNZero : N 0 = 0 := by
    simpa only [N, zero_mul, Real.exp_zero, one_mul] using hMean
  have hZOne : maierSaupeAngularZ 0 = 1 := by
    norm_num [maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]
  have hUpdate (x : ℝ) : maierSaupeFieldUpdate b x = N x / maierSaupeAngularZ x / (2 * b) := by
    unfold maierSaupeFieldUpdate maierSaupeDensityMoment maierSaupeGibbsDensity
    rw [maierSaupe_selection_angular_integral]
    congr 1
    unfold N
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    unfold P
    ring
  refine ⟨by rw [hUpdate, hNZero, zero_div, zero_div], ?_⟩
  rw [show maierSaupeFieldUpdate b = _ from funext hUpdate]
  convert (hN.div hZ (by rw [hZOne]; norm_num)).div_const (2 * b) using 1
  rw [hZOne, hNZero]
  field_simp [hb.ne'] <;> ring

/-- Above the isotropic coupling threshold, every sufficiently small positive
seed converges to the same least positive self-consistent field. -/
theorem maierSaupe_small_positive_seed_selects_least (b : ℝ) (hb : 0 < b) (hSpin : b < 1 / 10) :
    ∃ ε > 0, ∃ y : ℝ,
      IsLeast {z : ℝ | 0 < z ∧ maierSaupeFieldUpdate b z = z} y ∧
        ∀ x ∈ Ioo 0 ε, Tendsto (fun n : ℕ => (maierSaupeFieldUpdate b)^[n] x)
          atTop (𝓝 y) := by
  let F := maierSaupeFieldUpdate b
  have hMono : Monotone F := maierSaupe_field_update_monotone b hb
  obtain ⟨hZero, hDeriv⟩ := maierSaupe_field_update_isotropic_response b hb
  have hSlope := hDeriv.tendsto_slope_zero_right
  have hSlopeGt : (1 : ℝ) < 1 / (10 * b) := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hEventually : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < F x := by
    filter_upwards [hSlope.eventually (Ioi_mem_nhds hSlopeGt), self_mem_nhdsWithin] with x hx hxPos
    have hRatio : 1 < F x / x := by
      simpa only [zero_add, hZero, sub_zero, smul_eq_mul, div_eq_inv_mul] using hx
    simpa only [one_mul] using (lt_div_iff₀ (show 0 < x from hxPos)).1 hRatio
  obtain ⟨ε, hε, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  change 0 < ε at hε
  have hFrom (x : ℝ) (hx : x ∈ Ioo 0 ε) :
      ∃ y, IsLeast {z : ℝ | 0 < z ∧ F z = z} y ∧
        Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 y) := by
    have hFirst : x < F x := hSmall hx
    obtain ⟨_, y, hLimit, hFixed, _⟩ := maierSaupe_field_iteration_converges b x hb
    have hGrow (n : ℕ) : x ≤ F^[n] x := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hFirst.le.trans (hMono ih)
    have hyPositive : 0 < y := hx.1.trans_le (ge_of_tendsto hLimit (Eventually.of_forall hGrow))
    refine ⟨y, ⟨⟨hyPositive, hFixed⟩, ?_⟩, hLimit⟩
    intro z hz
    have hxz : x ≤ z := by
      by_contra! hlt
      exact (hSmall ⟨hz.1, hlt.trans hx.2⟩).ne hz.2.symm
    have hUpper (n : ℕ) : F^[n] x ≤ z := by
      induction n with
      | zero => exact hxz
      | succ n ih =>
          rw [Function.iterate_succ_apply', ← hz.2]
          exact hMono ih
    exact le_of_tendsto hLimit (Eventually.of_forall hUpper)
  obtain ⟨y, hy, _⟩ := hFrom (ε / 2) ⟨by positivity, by linarith⟩
  refine ⟨ε, hε, y, hy, ?_⟩
  intro x hx
  obtain ⟨z, hz, hLimit⟩ := hFrom x hx
  have hEq : z = y := le_antisymm (hz.2 hy.1) (hy.2 hz.1)
  simpa only [hEq] using hLimit

end Coelestis.SoftMatter
