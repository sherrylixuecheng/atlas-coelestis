import Coelestis.SoftMatter.MaierSaupeFieldIteration
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# PS-90 · Convergence of the signed uniaxial Maier–Saupe field iteration

The angular update is the quadrupolar moment of the actual normalized Gibbs
density divided by twice the positive inverse coupling. For two fields, the
pointwise product of the density difference and its log difference is
nonnegative. Normalization cancels the log-partition terms after integration,
so the update is monotone. Continuous dependence of integrals on the field
over the compact angular interval gives continuity. Each orbit is monotone
in the direction of its first step and bounded after that step. The limit
therefore solves the given Gibbs self-consistency equation.

This is the signed scalar iteration. It makes no global-minimum selection
or claim about orientational time evolution. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The normalized Gibbs moment gives an order-preserving signed field update. -/
theorem maierSaupe_field_update_monotone (b : ℝ) (hb : 0 < b) :
    Monotone (maierSaupeFieldUpdate b) := by
  intro x y hxy
  rcases hxy.eq_or_lt with hEq | hLt
  · rw [hEq]
  let q := maierSaupeGibbsDensity
  let P := maierSaupePolarOrder
  let μ := maierSaupeAngularMeasure
  let c := Real.log (maierSaupeAngularZ y) - Real.log (maierSaupeAngularZ x)
  obtain ⟨_, hxInt, hxMass, hxMoment, _⟩ := maierSaupe_signed_gibbs_admissible x
  obtain ⟨_, hyInt, hyMass, hyMoment, _⟩ := maierSaupe_signed_gibbs_admissible y
  have hPositive (t u : ℝ) : 0 < q t u :=
    div_pos (Real.exp_pos _) (maierSaupeAngularZ_pos t)
  have hLog (t u : ℝ) : Real.log (q t u) = t * P u - Real.log (maierSaupeAngularZ t) := by
    change Real.log (Real.exp (t * P u) / maierSaupeAngularZ t) = _
    rw [Real.log_div (Real.exp_pos _).ne' (maierSaupeAngularZ_pos t).ne', Real.log_exp]
  have hPoint (u : ℝ) : 0 ≤ (q y u - q x u) * ((y - x) * P u - c) := by
    have hLogDiff : (y - x) * P u - c = Real.log (q y u) - Real.log (q x u) := by
      rw [hLog, hLog]
      dsimp only [c]
      ring
    rw [hLogDiff]
    rcases le_total (q x u) (q y u) with hLe | hGe
    · exact mul_nonneg (sub_nonneg.mpr hLe)
        (sub_nonneg.mpr (Real.log_le_log (hPositive x u) hLe))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hGe)
        (sub_nonpos.mpr (Real.log_le_log (hPositive y u) hGe))
  have hExpand : (fun u => (q y u - q x u) * ((y - x) * P u - c)) =
      fun u => (y - x) * (q y u * P u - q x u * P u) - c * (q y u - q x u) := by
    funext u
    ring
  have hTerms : (∫ u, (y - x) * (q y u * P u - q x u * P u) - c * (q y u - q x u) ∂μ) =
      (∫ u, (y - x) * (q y u * P u - q x u * P u) ∂μ) - (∫ u, c * (q y u - q x u) ∂μ) :=
    integral_sub ((hyMoment.sub hxMoment).const_mul (y - x)) ((hyInt.sub hxInt).const_mul c)
  have hMomentIntegral : (∫ u, q y u * P u - q x u * P u ∂μ) =
      (∫ u, q y u * P u ∂μ) - (∫ u, q x u * P u ∂μ) := integral_sub hyMoment hxMoment
  have hDensityIntegral : (∫ u, q y u - q x u ∂μ) =
      (∫ u, q y u ∂μ) - (∫ u, q x u ∂μ) := integral_sub hyInt hxInt
  have hIntegrated := integral_nonneg (μ := μ) hPoint
  rw [hExpand, hTerms, integral_const_mul, integral_const_mul, hMomentIntegral,
    hDensityIntegral, hyMass, hxMass, sub_self, mul_zero, sub_zero] at hIntegrated
  have hMoment : maierSaupeDensityMoment (q x) ≤ maierSaupeDensityMoment (q y) :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hIntegrated (sub_pos.mpr hLt))
  exact div_le_div_of_nonneg_right hMoment (by positivity)

/-- Compact angular integration gives continuous dependence on the molecular field. -/
theorem maierSaupe_field_update_continuous (b : ℝ) :
    Continuous (maierSaupeFieldUpdate b) := by
  have hZ : Continuous maierSaupeAngularZ := by
    unfold maierSaupeAngularZ
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
      isCompact_Icc
  have hP : Continuous maierSaupePolarOrder := by unfold maierSaupePolarOrder; fun_prop
  have hDensity : Continuous (fun u : ℝ × ℝ => maierSaupeGibbsDensity u.1 u.2) := by
    unfold maierSaupeGibbsDensity
    exact (Real.continuous_exp.comp (continuous_fst.mul (hP.comp continuous_snd))).div
      (hZ.comp continuous_fst) (fun u => (maierSaupeAngularZ_pos u.1).ne')
  have hMoment : Continuous (fun x : ℝ =>
      maierSaupeDensityMoment (maierSaupeGibbsDensity x)) := by
    unfold maierSaupeDensityMoment maierSaupeAngularMeasure
    simp_rw [integral_smul_measure, ← integral_Icc_eq_integral_Ioc]
    have hIntegral : Continuous (fun x : ℝ => ∫ u in Icc (-1 : ℝ) 1,
        maierSaupeGibbsDensity x u * maierSaupePolarOrder u) :=
      continuous_parametric_integral_of_continuous
        (f := fun x u => maierSaupeGibbsDensity x u * maierSaupePolarOrder u)
        (hDensity.mul (hP.comp continuous_snd)) isCompact_Icc
    simpa only [smul_eq_mul] using hIntegral.const_mul (ENNReal.toReal ((2 : ℝ≥0∞)⁻¹))
  exact hMoment.div_const _

/-- Every signed orbit of the angular Gibbs update at positive inverse coupling is
monotone or antitone and converges to a self-consistent field. -/
theorem maierSaupe_field_iteration_converges (b x : ℝ) (hb : 0 < b) :
    let orbit (n : ℕ) := (maierSaupeFieldUpdate b)^[n] x
    (Monotone orbit ∨ Antitone orbit) ∧
      ∃ limit : ℝ, Tendsto orbit atTop (𝓝 limit) ∧
        maierSaupeFieldUpdate b limit = limit ∧ |limit| ≤ 1 / (2 * b) := by
  let F := maierSaupeFieldUpdate b
  let orbit (n : ℕ) := F^[n] x
  have hMono : Monotone F := maierSaupe_field_update_monotone b hb
  have hStep (n : ℕ) : orbit (n + 1) = F (orbit n) := Function.iterate_succ_apply' _ _ _
  have hDirection : Monotone orbit ∨ Antitone orbit := by
    rcases le_total x (F x) with hUp | hDown
    · left
      apply monotone_nat_of_le_succ
      intro n
      change F^[n] x ≤ F^[n + 1] x
      rw [Function.iterate_succ_apply]
      exact hMono.iterate n hUp
    · right
      apply antitone_nat_of_succ_le
      intro n
      change F^[n + 1] x ≤ F^[n] x
      rw [Function.iterate_succ_apply]
      exact hMono.iterate n hDown
  let M := max |x| (1 / (2 * b))
  have hBound (n : ℕ) : |orbit n| ≤ M := by
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
        rw [hStep]
        exact (maierSaupe_field_update_bound b (orbit n) hb).trans (le_max_right _ _)
  have hLimit : ∃ y : ℝ, Tendsto orbit atTop (𝓝 y) := by
    rcases hDirection with hUp | hDown
    · refine ⟨_, tendsto_atTop_ciSup hUp ⟨M, ?_⟩⟩
      intro z hz
      obtain ⟨n, hn⟩ := hz
      rw [← hn]
      exact (le_abs_self _).trans (hBound n)
    · refine ⟨_, tendsto_atTop_ciInf hDown ⟨-M, ?_⟩⟩
      intro z hz
      obtain ⟨n, hn⟩ := hz
      rw [← hn]
      exact (abs_le.mp (hBound n)).1
  obtain ⟨y, hy⟩ := hLimit
  have hTail : Tendsto (fun n => orbit (n + 1)) atTop (𝓝 y) :=
    hy.comp (tendsto_add_atTop_nat 1)
  have hUpdated : Tendsto (fun n => orbit (n + 1)) atTop (𝓝 (F y)) := by
    have h : Tendsto (F ∘ orbit) atTop (𝓝 (F y)) :=
      ((maierSaupe_field_update_continuous b).continuousAt (x := y)).tendsto.comp hy
    simpa only [Function.comp_def, hStep] using h
  have hFixed : F y = y := tendsto_nhds_unique hUpdated hTail
  refine ⟨hDirection, y, hy, hFixed, ?_⟩
  rw [← hFixed]
  exact maierSaupe_field_update_bound b y hb

end Coelestis.SoftMatter
