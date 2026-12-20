import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion

namespace QFT

open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace

noncomputable section OperatorHolomorphicSemigroup

open scoped NNReal

lemma mul_exp_neg_le_inv_of_pos {u δ : ℝ} (hδ : 0 < δ) :
    u * Real.exp (-(u * δ)) ≤ δ⁻¹ := by
  have h1 : u * δ ≤ Real.exp (u * δ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (u * δ))
  have h2 : (u * δ) * Real.exp (-(u * δ)) ≤ 1 := by
    calc (u * δ) * Real.exp (-(u * δ))
        ≤ Real.exp (u * δ) * Real.exp (-(u * δ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc u * Real.exp (-(u * δ))
      = ((u * δ) * Real.exp (-(u * δ))) / δ := by
        field_simp [hδ.ne']
    _ ≤ 1 / δ := div_le_div_of_nonneg_right h2 hδ.le
    _ = δ⁻¹ := one_div δ

lemma sq_mul_exp_neg_le_four_div_sq {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) :
    u ^ 2 * Real.exp (-(u * δ)) ≤ 4 / δ ^ 2 := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have h1 := mul_exp_neg_le_inv_of_pos (u := u) hhalf
  have hexp : Real.exp (-(u * δ)) = Real.exp (-(u * (δ / 2))) * Real.exp (-(u * (δ / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : (u * Real.exp (-(u * (δ / 2)))) * (u * Real.exp (-(u * (δ / 2)))) ≤
      (δ / 2)⁻¹ * (δ / 2)⁻¹ :=
    mul_le_mul h1 h1 (mul_nonneg hu (Real.exp_pos _).le) (inv_nonneg.mpr hhalf.le)
  calc u ^ 2 * Real.exp (-(u * δ))
      = (u * Real.exp (-(u * (δ / 2)))) * (u * Real.exp (-(u * (δ / 2)))) := by
        rw [hexp]
        ring
    _ ≤ (δ / 2)⁻¹ * (δ / 2)⁻¹ := hprod
    _ = 4 / δ ^ 2 := by
        field_simp [hδ.ne']
        ring

def cpowOnReal (w z : ℂ) : ℂ :=
  if z.re ≤ 0 then 0 else Complex.exp (w * (Real.log z.re : ℂ))

def dcpowOnReal (w z : ℂ) : ℂ :=
  if z.re ≤ 0 then 0 else (Real.log z.re : ℂ) * Complex.exp (w * (Real.log z.re : ℂ))

lemma norm_cpowOnReal_eq {w z : ℂ} (hz : 0 < z.re) :
    ‖cpowOnReal w z‖ = z.re ^ w.re := by
  dsimp [cpowOnReal]
  rw [ite_eq_right (not_le.mpr hz), Complex.norm_exp]
  have hre : (w * (Real.log z.re : ℂ)).re = Real.log z.re * w.re := by
    simp [Complex.mul_re, mul_comm]
  rw [hre, Real.rpow_def_of_pos hz]

lemma norm_cpowOnReal_le_one {w z : ℂ} (hw : 0 ≤ w.re) (hz1 : z.re ≤ 1) :
    ‖cpowOnReal w z‖ ≤ 1 := by
  by_cases hz : z.re ≤ 0
  · simp [cpowOnReal, hz]
  · push Not at hz
    rw [norm_cpowOnReal_eq hz]
    exact Real.rpow_le_one hz.le hz1 hw

lemma cpowOnReal_add (w₁ w₂ z : ℂ) :
    cpowOnReal (w₁ + w₂) z = cpowOnReal w₁ z * cpowOnReal w₂ z := by
  by_cases hz : z.re ≤ 0
  · simp [cpowOnReal, hz]
  · simp [cpowOnReal, hz, add_mul, Complex.exp_add]

lemma cpowOnReal_star (w z : ℂ) :
    cpowOnReal (star w) z = star (cpowOnReal w z) := by
  by_cases hz : z.re ≤ 0
  · simp [cpowOnReal, hz]
  · dsimp [cpowOnReal]
    rw [ite_eq_right hz, ite_eq_right hz, ← Complex.exp_conj]
    congr 1
    simp

lemma continuous_cpowOnReal {w : ℂ} (hw : 0 < w.re) : Continuous (cpowOnReal w) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀.re < 0
  · have h_ev : cpowOnReal w =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz₀] with z hz
      exact ite_eq_left (le_of_lt hz)
    exact continuousAt_const.congr h_ev.symm
  · by_cases hz_pos : 0 < z₀.re
    · have h_ev : cpowOnReal w =ᶠ[𝓝 z₀]
          fun z => Complex.exp (w * (Real.log z.re : ℂ)) := by
        filter_upwards
          [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds hz_pos]
          with z hz
        exact ite_eq_right (not_le.mpr hz)
      have h_cont : ContinuousAt (fun z : ℂ => Complex.exp (w * (Real.log z.re : ℂ))) z₀ := by
        refine Complex.continuous_exp.continuousAt.comp ?_
        refine ContinuousAt.mul continuousAt_const ?_
        exact Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hz_pos.ne').comp Complex.continuous_re.continuousAt)
      exact h_cont.congr h_ev.symm
    · have hz_zero : z₀.re = 0 := le_antisymm (not_lt.mp hz_pos) (not_lt.mp hz₀)
      rw [Metric.continuousAt_iff]
      intro ε hε
      have h_rpow : ContinuousAt (fun x : ℝ => x ^ w.re) 0 :=
        Real.continuousAt_rpow_const 0 w.re (Or.inr hw.le)
      rw [Metric.continuousAt_iff] at h_rpow
      have h0_rpow : (0 : ℝ) ^ w.re = 0 := Real.zero_rpow hw.ne'
      rcases h_rpow ε hε with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun z hz => ?_⟩
      have hz0_val : cpowOnReal w z₀ = 0 := ite_eq_left (le_of_eq hz_zero)
      rw [dist_eq_norm, hz0_val, sub_zero]
      by_cases hle : z.re ≤ 0
      · simp [cpowOnReal, hle, hε]
      · push Not at hle
        rw [norm_cpowOnReal_eq hle]
        have hre_dist : dist z.re 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          have hsub : z.re = (z - z₀).re := by simp [hz_zero]
          rw [hsub]
          exact (Complex.abs_re_le_norm (z - z₀)).trans_lt (by rwa [dist_eq_norm] at hz)
        have h1 := hδ hre_dist
        rwa [h0_rpow, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hle.le _)] at h1

lemma continuous_dcpowOnReal {w : ℂ} (hw : 0 < w.re) : Continuous (dcpowOnReal w) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀.re < 0
  · have h_ev : dcpowOnReal w =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz₀] with z hz
      exact ite_eq_left (le_of_lt hz)
    exact continuousAt_const.congr h_ev.symm
  · by_cases hz_pos : 0 < z₀.re
    · have h_ev : dcpowOnReal w =ᶠ[𝓝 z₀]
          fun z => (Real.log z.re : ℂ) * Complex.exp (w * (Real.log z.re : ℂ)) := by
        filter_upwards
          [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds hz_pos]
          with z hz
        exact ite_eq_right (not_le.mpr hz)
      have h_log : ContinuousAt (fun z : ℂ => (Real.log z.re : ℂ)) z₀ :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hz_pos.ne').comp Complex.continuous_re.continuousAt)
      have h_cont : ContinuousAt
          (fun z : ℂ => (Real.log z.re : ℂ) * Complex.exp (w * (Real.log z.re : ℂ))) z₀ :=
        h_log.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul h_log))
      exact h_cont.congr h_ev.symm
    · have hz_zero : z₀.re = 0 := le_antisymm (not_lt.mp hz_pos) (not_lt.mp hz₀)
      rw [Metric.continuousAt_iff]
      intro ε hε
      let c : ℝ := 2 / w.re
      have hc_pos : 0 < c := div_pos zero_lt_two hw
      have h_rpow : ContinuousAt (fun x : ℝ => c * x ^ (w.re / 2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (w.re / 2) (Or.inr (half_pos hw).le))
      rw [Metric.continuousAt_iff] at h_rpow
      have h0_val : c * (0 : ℝ) ^ (w.re / 2) = 0 := by
        rw [Real.zero_rpow (half_pos hw).ne', mul_zero]
      rcases h_rpow ε hε with ⟨δ₁, hδ₁_pos, hδ₁⟩
      let δ := min δ₁ 1
      have hδ_pos : 0 < δ := lt_min hδ₁_pos zero_lt_one
      refine ⟨δ, hδ_pos, fun z hz => ?_⟩
      have hz0_val : dcpowOnReal w z₀ = 0 := ite_eq_left (le_of_eq hz_zero)
      rw [dist_eq_norm, hz0_val, sub_zero]
      by_cases hle : z.re ≤ 0
      · simp [dcpowOnReal, hle, hε]
      · push Not at hle
        have hre_lt_δ : z.re < δ := by
          have h1 : |z.re - z₀.re| < δ :=
            (Complex.abs_re_le_norm (z - z₀)).trans_lt (by rwa [dist_eq_norm] at hz)
          rw [hz_zero, sub_zero, abs_of_pos hle] at h1
          exact h1
        have hre_le_one : z.re ≤ 1 := hre_lt_δ.le.trans (min_le_right _ _)
        dsimp [dcpowOnReal]
        rw [ite_eq_right (not_le.mpr hle), norm_mul, Complex.norm_real, Complex.norm_exp]
        have h_abs_log : ‖Real.log z.re‖ = -Real.log z.re := by
          rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hle.le hre_le_one)]
        have h_re_mul : (w * (Real.log z.re : ℂ)).re =
            -((-Real.log z.re) * (w.re / 2)) + Real.log z.re * (w.re / 2) := by
          simp [Complex.mul_re]
          ring
        rw [h_abs_log, h_re_mul, Real.exp_add, ← mul_assoc]
        have h_u_bd := mul_exp_neg_le_inv_of_pos (u := -Real.log z.re) (half_pos hw)
        have h_inv_eq : (w.re / 2)⁻¹ = c := by
          dsimp [c]
          field_simp [hw.ne']
        rw [h_inv_eq] at h_u_bd
        have h_rpow_eq : Real.exp (Real.log z.re * (w.re / 2)) = z.re ^ (w.re / 2) :=
          (Real.rpow_def_of_pos hle (w.re / 2)).symm
        rw [h_rpow_eq]
        have h_le : (-Real.log z.re * Real.exp (-(-Real.log z.re * (w.re / 2)))) *
            z.re ^ (w.re / 2) ≤ c * z.re ^ (w.re / 2) :=
          mul_le_mul_of_nonneg_right h_u_bd (Real.rpow_nonneg hle.le _)
        have hre_dist : dist z.re 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hle]
          exact hre_lt_δ.trans_le (min_le_left _ _)
        have h_lt := hδ₁ hre_dist
        rw [h0_val, Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hle.le _))] at h_lt
        exact h_le.trans_lt h_lt

lemma norm_cpowOnReal_taylor_le {w₀ h z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hw_re : ∀ t : ℂ, ‖t‖ ≤ ‖h‖ → δ ≤ (w₀ + t).re)
    (hz_le_one : z.re ≤ 1) :
    ‖cpowOnReal (w₀ + h) z - cpowOnReal w₀ z - h * dcpowOnReal w₀ z‖ ≤
      (4 / δ ^ 2) * ‖h‖ ^ 2 := by
  by_cases hz : z.re ≤ 0
  · simp only [cpowOnReal, dcpowOnReal, ite_eq_left hz, mul_zero, sub_zero, norm_zero]
    positivity
  · push Not at hz
    let L : ℝ := Real.log z.re
    have hL_nonpos : L ≤ 0 := Real.log_nonpos hz.le hz_le_one
    have hu_nn : 0 ≤ -L := neg_nonneg.mpr hL_nonpos
    let φ : ℂ → ℂ := fun t =>
      Complex.exp ((w₀ + t) * (L : ℂ)) - Complex.exp (w₀ * (L : ℂ)) -
        t * ((L : ℂ) * Complex.exp (w₀ * (L : ℂ)))
    let φ' : ℂ → ℂ := fun t =>
      (L : ℂ) * (Complex.exp ((w₀ + t) * (L : ℂ)) - Complex.exp (w₀ * (L : ℂ)))
    let φ'' : ℂ → ℂ := fun t =>
      (L : ℂ) ^ 2 * Complex.exp ((w₀ + t) * (L : ℂ))
    have h_deriv1 : ∀ t : ℂ, HasDerivAt φ (φ' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℂ => (w₀ + s) * (L : ℂ)) (1 * (L : ℂ)) t :=
        ((hasDerivAt_id t).const_add w₀).mul_const (L : ℂ)
      have h2 : HasDerivAt (fun s : ℂ => Complex.exp ((w₀ + s) * (L : ℂ)))
          (Complex.exp ((w₀ + t) * (L : ℂ)) * (1 * (L : ℂ))) t := h1.cexp
      have h3 : HasDerivAt (fun s : ℂ => s * ((L : ℂ) * Complex.exp (w₀ * (L : ℂ))))
          (1 * ((L : ℂ) * Complex.exp (w₀ * (L : ℂ)))) t :=
        (hasDerivAt_id t).mul_const _
      exact ((h2.sub_const (Complex.exp (w₀ * (L : ℂ)))).sub h3).congr_deriv (by dsimp [φ']; ring)
    have h_deriv2 : ∀ t : ℂ, HasDerivAt φ' (φ'' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℂ => (w₀ + s) * (L : ℂ)) (1 * (L : ℂ)) t :=
        ((hasDerivAt_id t).const_add w₀).mul_const (L : ℂ)
      exact ((h1.cexp.sub_const (Complex.exp (w₀ * (L : ℂ)))).const_mul (L : ℂ)).congr_deriv
        (by dsimp [φ'']; ring)
    have h_bd2 : ∀ t ∈ Metric.closedBall (0 : ℂ) ‖h‖, ‖φ'' t‖ ≤ 4 / δ ^ 2 := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      dsimp [φ'']
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos hL_nonpos, Complex.norm_exp]
      have hre : ((w₀ + t) * (L : ℂ)).re = -((-L) * (w₀ + t).re) := by
        simp [Complex.mul_re]
        ring
      rw [hre]
      have hexp_le : Real.exp (-((-L) * (w₀ + t).re)) ≤ Real.exp (-((-L) * δ)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hw_re t ht) hu_nn))
      exact (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (-L))).trans
        (sq_mul_exp_neg_le_four_div_sq hu_nn hδ)
    have h_conv : Convex ℝ (Metric.closedBall (0 : ℂ) ‖h‖) := convex_closedBall 0 ‖h‖
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖h‖ := by simp
    have hh_mem : h ∈ Metric.closedBall (0 : ℂ) ‖h‖ := by simp
    have h_bd1 : ∀ t ∈ Metric.closedBall (0 : ℂ) ‖h‖, ‖φ' t‖ ≤ (4 / δ ^ 2) * ‖h‖ := by
      intro t ht
      have h_mvt := h_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (h_deriv2 s).hasDerivWithinAt) h_bd2 h0_mem ht
      have hφ'0 : φ' 0 = 0 := by simp [φ']
      rw [hφ'0, sub_zero, sub_zero] at h_mvt
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      exact h_mvt.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have h_mvt0 := h_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (h_deriv1 s).hasDerivWithinAt) h_bd1 h0_mem hh_mem
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at h_mvt0
    have h_eq : cpowOnReal (w₀ + h) z - cpowOnReal w₀ z - h * dcpowOnReal w₀ z = φ h := by
      dsimp [cpowOnReal, dcpowOnReal, φ, L]
      rw [ite_eq_right (not_le.mpr hz), ite_eq_right (not_le.mpr hz), ite_eq_right (not_le.mpr hz)]
    rw [h_eq]
    calc ‖φ h‖ ≤ (4 / δ ^ 2 * ‖h‖) * ‖h‖ := h_mvt0
      _ = (4 / δ ^ 2) * ‖h‖ ^ 2 := by ring

section OperatorCFC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cfcCpow (A : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  cfc (cpowOnReal w) A

lemma spectrum_complex_mem_Icc_of_nonneg_contraction {A : H →L[ℂ] H}
    (hA_pos : 0 ≤ A) (hA_norm : ‖A‖ ≤ 1) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    (z.re : ℂ) = z ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  have h_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA_pos
  have : IsStarNormal A := h_sa.isStarNormal
  have h_real : (z.re : ℂ) = z :=
    (SpectrumRestricts.real_iff.mp h_sa.spectrumRestricts z hz).symm
  have hz_norm : ‖z‖ ≤ 1 :=
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hz).trans hA_norm
  have hz_le_one : z.re ≤ 1 := (Complex.re_le_norm z).trans hz_norm
  have hz_mem_real : z.re ∈ spectrum ℝ A := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    change (z.re : ℂ) ∈ spectrum ℂ A
    rwa [h_real]
  exact ⟨h_real, spectrum_nonneg_of_nonneg hA_pos hz_mem_real, hz_le_one⟩

lemma norm_cfcCpow_le_one {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) (hA_norm : ‖A‖ ≤ 1)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖cfcCpow A w‖ ≤ 1 := by
  unfold cfcCpow
  refine norm_cfc_le zero_le_one (fun z hz => ?_)
  exact norm_cpowOnReal_le_one hw
    (spectrum_complex_mem_Icc_of_nonneg_contraction hA_pos hA_norm hz).2.2

lemma cfcCpow_add {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) {w₁ w₂ : ℂ}
    (hw₁ : 0 < w₁.re) (hw₂ : 0 < w₂.re) :
    cfcCpow A (w₁ + w₂) = (cfcCpow A w₁).comp (cfcCpow A w₂) := by
  have h_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA_pos
  have : IsStarNormal A := h_sa.isStarNormal
  unfold cfcCpow
  change cfc (cpowOnReal (w₁ + w₂)) A = cfc (cpowOnReal w₁) A * cfc (cpowOnReal w₂) A
  rw [← cfc_mul (cpowOnReal w₁) (cpowOnReal w₂) A
    (continuous_cpowOnReal hw₁).continuousOn (continuous_cpowOnReal hw₂).continuousOn]
  exact cfc_congr (fun z _ => cpowOnReal_add w₁ w₂ z)

lemma star_cfcCpow (A : H →L[ℂ] H) (w : ℂ) :
    star (cfcCpow A w) = cfcCpow A (star w) := by
  unfold cfcCpow
  rw [← cfc_star]
  exact cfc_congr (fun z _ => (cpowOnReal_star w z).symm)

lemma inner_cfcCpow_adjoint (A : H →L[ℂ] H) (w : ℂ) (x y : H) :
    ⟪cfcCpow A w x, y⟫_ℂ = ⟪x, cfcCpow A (star w) y⟫_ℂ := by
  rw [← star_cfcCpow A w, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]

lemma commute_cfcCpow {A B : H →L[ℂ] H} (hA_pos : 0 ≤ A)
    (hcomm : B.comp A = A.comp B) (w : ℂ) :
    B.comp (cfcCpow A w) = (cfcCpow A w).comp B := by
  have h_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA_pos
  have h_comm_ab : Commute A B := hcomm.symm
  exact (h_sa.commute_cfc h_comm_ab (cpowOnReal w)).eq.symm

lemma nnrpow_eq_cfcCpow {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) (hA_norm : ‖A‖ ≤ 1)
    {y : ℝ≥0} (hy : 0 < y) :
    A ^ y = cfcCpow A ((y : ℝ) : ℂ) := by
  have hy_real : (0 : ℝ) < (y : ℝ) := hy
  have h_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA_pos
  rw [CFC.nnrpow_eq_rpow hy, CFC.rpow_eq_cfc_real hA_pos, cfc_real_eq_complex _ h_sa]
  unfold cfcCpow
  refine cfc_congr (fun z hz => ?_)
  have hz_spec := spectrum_complex_mem_Icc_of_nonneg_contraction hA_pos hA_norm hz
  by_cases hz0 : z.re ≤ 0
  · have hz_eq0 : z.re = 0 := le_antisymm hz0 hz_spec.2.1
    simp [cpowOnReal, hz_eq0, Real.zero_rpow hy_real.ne']
  · push Not at hz0
    dsimp [cpowOnReal]
    rw [ite_eq_right (not_le.mpr hz0), Real.rpow_def_of_pos hz0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring

lemma hasDerivAt_cfcCpow {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) (hA_norm : ‖A‖ ≤ 1)
    {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasDerivAt (cfcCpow A) (cfc (dcpowOnReal w₀) A) w₀ := by
  have h_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA_pos
  have : IsStarNormal A := h_sa.isStarNormal
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := w₀.re / 2
  have hδ : 0 < δ := half_pos hw₀
  let K : ℝ := 4 / δ ^ 2 + 1
  have hK : 0 < K := by positivity
  let r : ℝ := min δ (c / K)
  have hr : 0 < r := lt_min hδ (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_δ : ‖h‖ < δ := hh.trans_le (min_le_left _ _)
  have hh_lt_cK : ‖h‖ ≤ c / K := hh.le.trans (min_le_right _ _)
  have hw_re : ∀ t : ℂ, ‖t‖ ≤ ‖h‖ → δ ≤ (w₀ + t).re := by
    intro t ht
    have ht_re : -δ < t.re := by
      have habs : |t.re| < δ := (Complex.abs_re_le_norm t).trans_lt (ht.trans_lt hh_lt_δ)
      exact (abs_lt.mp habs).1
    dsimp [δ] at ht_re ⊢
    linarith
  have hw_pos : 0 < (w₀ + h).re := hδ.trans_le (hw_re h le_rfl)
  have h_cfc_lin : cfcCpow A (w₀ + h) - cfcCpow A w₀ - h • cfc (dcpowOnReal w₀) A =
      cfc (fun z => cpowOnReal (w₀ + h) z - cpowOnReal w₀ z - h * dcpowOnReal w₀ z) A := by
    unfold cfcCpow
    have hc1 := (continuous_cpowOnReal hw_pos).continuousOn (s := spectrum ℂ A)
    have hc0 := (continuous_cpowOnReal hw₀).continuousOn (s := spectrum ℂ A)
    have hcd := (continuous_dcpowOnReal hw₀).continuousOn (s := spectrum ℂ A)
    have h1 := cfc_smul (-1 : ℂ) (cpowOnReal w₀) A hc0
    have h2 := cfc_smul (-h) (dcpowOnReal w₀) A hcd
    have h3 := cfc_add (a := A) (cpowOnReal (w₀ + h)) (fun z => (-1 : ℂ) • cpowOnReal w₀ z)
      hc1 ((continuousOn_const (c := (-1 : ℂ))).smul hc0)
    have h4 := cfc_add (a := A)
      (fun z => cpowOnReal (w₀ + h) z + (-1 : ℂ) • cpowOnReal w₀ z)
      (fun z => (-h) • dcpowOnReal w₀ z)
      (hc1.add ((continuousOn_const (c := (-1 : ℂ))).smul hc0))
      ((continuousOn_const (c := -h)).smul hcd)
    have h_eq_fn : (fun z => cpowOnReal (w₀ + h) z - cpowOnReal w₀ z - h * dcpowOnReal w₀ z) =
        fun z => (cpowOnReal (w₀ + h) z + (-1 : ℂ) • cpowOnReal w₀ z) +
          (-h) • dcpowOnReal w₀ z := by
      ext z
      simp [sub_eq_add_neg]
    rw [h_eq_fn, h4, h3, h1, h2]
    simp [sub_eq_add_neg]
  rw [h_cfc_lin]
  have h_bd : ‖cfc (fun z => cpowOnReal (w₀ + h) z - cpowOnReal w₀ z -
      h * dcpowOnReal w₀ z) A‖ ≤ (4 / δ ^ 2) * ‖h‖ ^ 2 := by
    refine norm_cfc_le (by positivity) (fun z hz => ?_)
    exact norm_cpowOnReal_taylor_le hδ hw_re
      (spectrum_complex_mem_Icc_of_nonneg_contraction hA_pos hA_norm hz).2.2
  calc ‖cfc (fun z => cpowOnReal (w₀ + h) z - cpowOnReal w₀ z - h * dcpowOnReal w₀ z) A‖
      ≤ (4 / δ ^ 2) * ‖h‖ ^ 2 := h_bd
    _ ≤ K * ‖h‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖h‖)
        dsimp [K]
        linarith
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        exact (le_div_iff₀' hK).mp hh_lt_cK

lemma continuousAt_cfcCpow {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) (hA_norm : ‖A‖ ≤ 1)
    {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    ContinuousAt (cfcCpow A) w₀ :=
  (hasDerivAt_cfcCpow hA_pos hA_norm hw₀).continuousAt

lemma semigroup_dyadic_unit_eq_nnrpow {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t) (m : ℕ) :
    T ((1 / 2 ^ m : ℝ≥0)) = (T 1) ^ ((1 / 2 ^ m : ℝ≥0)) := by
  induction m with
  | zero =>
    have h1 : ((1 / 2 ^ 0 : ℝ≥0)) = 1 := by norm_num
    rw [h1, CFC.nnrpow_one (T 1) (hpos 1)]
  | succ m ih =>
    let d : ℝ≥0 := 1 / 2 ^ (m + 1)
    have hd_add : d + d = 1 / 2 ^ m := by
      ext
      dsimp [d]
      ring
    have h_sq : T d * T d = (T 1) ^ ((1 / 2 ^ m : ℝ≥0)) := by
      change (T d).comp (T d) = _
      rw [← hadd d d, hd_add, ih]
    have h_sqrt : CFC.sqrt ((T 1) ^ ((1 / 2 ^ m : ℝ≥0))) = T d :=
      (CFC.sqrt_eq_iff _ _ CFC.nnrpow_nonneg (hpos d)).mpr h_sq
    have h_half : ((1 / 2 ^ m : ℝ≥0)) / 2 = d := by
      ext
      dsimp [d]
      ring
    rw [CFC.sqrt_nnrpow, h_half] at h_sqrt
    exact h_sqrt.symm

lemma semigroup_dyadic_eq_nnrpow {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t) (m k : ℕ) :
    T (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ m : ℝ≥0)) =
      (T 1) ^ (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ m : ℝ≥0)) := by
  induction k with
  | zero =>
    simpa [one_div] using semigroup_dyadic_unit_eq_nnrpow hadd hpos m
  | succ k ih =>
    let d : ℝ≥0 := 1 / 2 ^ m
    have hd_pos : 0 < d := by
      dsimp [d]
      positivity
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ≥0) * d := mul_pos (by positivity) hd_pos
    have h_split : (((k + 1 + 1 : ℕ) : ℝ≥0) * d) = ((k + 1 : ℕ) : ℝ≥0) * d + d := by
      push_cast
      ring
    change T (((k + 1 + 1 : ℕ) : ℝ≥0) * d) = (T 1) ^ (((k + 1 + 1 : ℕ) : ℝ≥0) * d)
    rw [h_split, hadd, CFC.nnrpow_add hk_pos hd_pos, ih,
        semigroup_dyadic_unit_eq_nnrpow hadd hpos m]
    rfl

theorem semigroup_eq_cfcCpow_of_pos {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {t : ℝ≥0} (ht : 0 < t) :
    T t = cfcCpow (T 1) ((t : ℝ) : ℂ) := by
  let d : ℕ → ℝ≥0 := fun m =>
    ((Nat.floor ((t : ℝ) * 2 ^ m) + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ m : ℝ≥0)
  have hd_tendsto_real : Tendsto (fun m : ℕ => (d m : ℝ)) Filter.atTop (𝓝 (t : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm => ?_⟩
    have h2m_pos : (0 : ℝ) < 2 ^ m := by positivity
    have h_le1 : (t : ℝ) * 2 ^ m ≤ (Nat.floor ((t : ℝ) * 2 ^ m) + 1 : ℝ) :=
      (Nat.lt_floor_add_one _).le
    have h_fl : (Nat.floor ((t : ℝ) * 2 ^ m) : ℝ) ≤ (t : ℝ) * 2 ^ m :=
      Nat.floor_le (mul_nonneg t.2 h2m_pos.le)
    have h_le2 : (Nat.floor ((t : ℝ) * 2 ^ m) + 1 : ℝ) ≤ (t : ℝ) * 2 ^ m + 1 := by
      linarith
    have hd_val : (d m : ℝ) = (Nat.floor ((t : ℝ) * 2 ^ m) + 1 : ℝ) / 2 ^ m := by
      dsimp [d]
      push_cast
      ring
    have h_low : (t : ℝ) ≤ (d m : ℝ) := by
      rw [hd_val, le_div_iff₀ h2m_pos]
      exact h_le1
    have h_high : (d m : ℝ) - (t : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
      rw [hd_val, div_sub' h2m_pos.ne', div_le_iff₀ h2m_pos]
      have h_cancel : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_low)]
    have h_mono : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    exact (h_high.trans h_mono).trans_lt hN
  have hd_tendsto : Tendsto d Filter.atTop (𝓝 t) :=
    NNReal.tendsto_coe.mp hd_tendsto_real
  have hd_eq : ∀ m : ℕ, T (d m) = cfcCpow (T 1) ((d m : ℝ) : ℂ) := by
    intro m
    have hd_pos : 0 < d m := by
      dsimp [d]
      positivity
    rw [semigroup_dyadic_eq_nnrpow hadd hpos m (Nat.floor ((t : ℝ) * 2 ^ m)),
        nnrpow_eq_cfcCpow (hpos 1) hnorm1 hd_pos]
  ext x
  have hL : Tendsto (fun m : ℕ => T (d m) x) Filter.atTop (𝓝 (T t x)) :=
    ((hcont x).tendsto t).comp hd_tendsto
  have hR_op : Tendsto (fun m : ℕ => cfcCpow (T 1) ((d m : ℝ) : ℂ)) Filter.atTop
      (𝓝 (cfcCpow (T 1) ((t : ℝ) : ℂ))) := by
    have ht_re : 0 < (((t : ℝ) : ℂ)).re := by simpa using ht
    exact (continuousAt_cfcCpow (hpos 1) hnorm1 ht_re).tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hd_tendsto_real)
  have hR : Tendsto (fun m : ℕ => cfcCpow (T 1) ((d m : ℝ) : ℂ) x) Filter.atTop
      (𝓝 (cfcCpow (T 1) ((t : ℝ) : ℂ) x)) :=
    (ContinuousLinearMap.apply ℂ H x).continuous.tendsto _ |>.comp hR_op
  have h_congr : (fun m : ℕ => T (d m) x) = fun m : ℕ => cfcCpow (T 1) ((d m : ℝ) : ℂ) x := by
    ext m
    rw [hd_eq m]
  rw [h_congr] at hL
  exact tendsto_nhds_unique hL hR

lemma inner_cfcCpow_shift_eq_semigroup {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (x : H) :
    ⟪cfcCpow (T 1) (z + (δ₁ : ℂ)) x, cfcCpow (T 1) (z + (δ₂ : ℂ)) x⟫_ℂ =
      ⟪x, T ⟨2 * z.re + δ₁ + δ₂, by positivity⟩ x⟫_ℂ := by
  have hw₁ : 0 < (z + (δ₁ : ℂ)).re := by
    simp [Complex.add_re]
    linarith
  have hw₂ : 0 < (z + (δ₂ : ℂ)).re := by
    simp [Complex.add_re]
    linarith
  have hw₁_star : 0 < (star (z + (δ₁ : ℂ))).re := by
    simpa using hw₁
  have h_sum : star (z + (δ₁ : ℂ)) + (z + (δ₂ : ℂ)) = ((2 * z.re + δ₁ + δ₂ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  let t₁₂ : ℝ≥0 := ⟨2 * z.re + δ₁ + δ₂, by positivity⟩
  have ht₁₂_pos : 0 < t₁₂ := Subtype.mk_lt_mk.mpr (by positivity)
  rw [inner_cfcCpow_adjoint (T 1) (z + (δ₁ : ℂ))]
  change ⟪x, ((cfcCpow (T 1) (star (z + (δ₁ : ℂ)))).comp (cfcCpow (T 1) (z + (δ₂ : ℂ)))) x⟫_ℂ = _
  rw [← cfcCpow_add (hpos 1) hw₁_star hw₂, h_sum]
  have hT_eq := semigroup_eq_cfcCpow_of_pos hadd hpos hnorm1 hcont ht₁₂_pos
  change _ = ⟪x, T t₁₂ x⟫_ℂ
  rw [hT_eq]
  rfl

lemma exists_delta_cfcCpow_shift_sub_lt {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < η → 0 < δ₂ → δ₂ < η →
      ‖cfcCpow (T 1) (z + (δ₁ : ℂ)) x - cfcCpow (T 1) (z + (δ₂ : ℂ)) x‖ < ε := by
  let t₀ : ℝ≥0 := ⟨2 * z.re, mul_nonneg zero_le_two hz⟩
  let g : ℝ≥0 → ℝ := fun t => RCLike.re ⟪x, T t x⟫_ℂ
  have hg_cont : Continuous g := by
    change Continuous (RCLike.reCLM ∘ fun t : ℝ≥0 => ⟪x, T t x⟫_ℂ)
    exact RCLike.reCLM.continuous.comp ((continuous_const (y := x)).inner (hcont x))
  have hε_sq : 0 < ε ^ 2 / 4 := by positivity
  rcases Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t₀)) (ε ^ 2 / 4) hε_sq with
    ⟨η₀, hη₀_pos, hη₀⟩
  refine ⟨η₀ / 2, half_pos hη₀_pos, fun δ₁ δ₂ hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt => ?_⟩
  let u := cfcCpow (T 1) (z + (δ₁ : ℂ)) x
  let v := cfcCpow (T 1) (z + (δ₂ : ℂ)) x
  let t₁₁ : ℝ≥0 := ⟨2 * z.re + δ₁ + δ₁, by positivity⟩
  let t₁₂ : ℝ≥0 := ⟨2 * z.re + δ₁ + δ₂, by positivity⟩
  let t₂₂ : ℝ≥0 := ⟨2 * z.re + δ₂ + δ₂, by positivity⟩
  have hu_sq : ‖u‖ ^ 2 = g t₁₁ := by
    rw [@norm_sq_eq_re_inner ℂ H _ _ _ u]
    dsimp [u, g, t₁₁]
    rw [inner_cfcCpow_shift_eq_semigroup hadd hpos hnorm1 hcont hz hδ₁_pos hδ₁_pos x]
  have hv_sq : ‖v‖ ^ 2 = g t₂₂ := by
    rw [@norm_sq_eq_re_inner ℂ H _ _ _ v]
    dsimp [v, g, t₂₂]
    rw [inner_cfcCpow_shift_eq_semigroup hadd hpos hnorm1 hcont hz hδ₂_pos hδ₂_pos x]
  have huv : RCLike.re ⟪u, v⟫_ℂ = g t₁₂ := by
    dsimp [u, v, g, t₁₂]
    rw [inner_cfcCpow_shift_eq_semigroup hadd hpos hnorm1 hcont hz hδ₁_pos hδ₂_pos x]
  have h_dist₁₁ : dist t₁₁ t₀ < η₀ := by
    change |(2 * z.re + δ₁ + δ₁) - 2 * z.re| < η₀
    have h_eq : (2 * z.re + δ₁ + δ₁) - 2 * z.re = δ₁ + δ₁ := by ring
    rw [h_eq, abs_of_pos (by positivity)]
    linarith
  have h_dist₁₂ : dist t₁₂ t₀ < η₀ := by
    change |(2 * z.re + δ₁ + δ₂) - 2 * z.re| < η₀
    have h_eq : (2 * z.re + δ₁ + δ₂) - 2 * z.re = δ₁ + δ₂ := by ring
    rw [h_eq, abs_of_pos (by positivity)]
    linarith
  have h_dist₂₂ : dist t₂₂ t₀ < η₀ := by
    change |(2 * z.re + δ₂ + δ₂) - 2 * z.re| < η₀
    have h_eq : (2 * z.re + δ₂ + δ₂) - 2 * z.re = δ₂ + δ₂ := by ring
    rw [h_eq, abs_of_pos (by positivity)]
    linarith
  have hb₁₁ : |g t₁₁ - g t₀| < ε ^ 2 / 4 := by
    simpa [Real.dist_eq] using hη₀ h_dist₁₁
  have hb₁₂ : |g t₁₂ - g t₀| < ε ^ 2 / 4 := by
    simpa [Real.dist_eq] using hη₀ h_dist₁₂
  have hb₂₂ : |g t₂₂ - g t₀| < ε ^ 2 / 4 := by
    simpa [Real.dist_eq] using hη₀ h_dist₂₂
  have h_norm_sq : ‖u - v‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) u v, hu_sq, hv_sq, huv]
    have h_split : g t₁₁ - 2 * g t₁₂ + g t₂₂ =
        (g t₁₁ - g t₀) - 2 * (g t₁₂ - g t₀) + (g t₂₂ - g t₀) := by ring
    rw [h_split]
    linarith [le_abs_self (g t₁₁ - g t₀), neg_abs_le (g t₁₂ - g t₀), le_abs_self (g t₂₂ - g t₀)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h_norm_sq

lemma exists_tendsto_cfcCpow_nhdsGT_zero {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x : H) :
    ∃ y : H, Tendsto (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x) (𝓝[>] 0) (𝓝 y) := by
  let F : ℝ → H := fun δ => cfcCpow (T 1) (z + (δ : ℂ)) x
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n => by
    dsimp [s]
    positivity
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_cauchy : CauchySeq (fun n : ℕ => F (s n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_delta_cfcCpow_shift_sub_lt hadd hpos hnorm1 hcont hz x hε with ⟨η, hη, h_sub⟩
    rcases Metric.tendsto_atTop.mp hs_tendsto η hη with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_lt : s m < η := by
      have hm_d := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos m)] at hm_d
    have hn_lt : s n < η := by
      have hn_d := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos n)] at hn_d
    rw [dist_eq_norm]
    exact h_sub (s m) (s n) (hs_pos m) hm_lt (hs_pos n) hn_lt
  rcases cauchySeq_tendsto_of_complete h_cauchy with ⟨y, hy⟩
  refine ⟨y, Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)⟩
  rcases exists_delta_cfcCpow_shift_sub_lt hadd hpos hnorm1 hcont hz x (half_pos hε) with
    ⟨η, hη, h_sub⟩
  rcases Metric.tendsto_atTop.mp hs_tendsto η hη with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hsN_lt : s N < η := by
    have h_d := hN₁ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos N)] at h_d
  have hFN_lt : ‖F (s N) - y‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ N (le_max_right _ _)
  refine ⟨η, hη, fun δ hδ_pos hδ_dist => ?_⟩
  have hδ_lt : δ < η := by
    have hδ_pos' : 0 < δ := hδ_pos
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos'] at hδ_dist
  rw [dist_eq_norm]
  calc ‖F δ - y‖
      ≤ ‖F δ - F (s N)‖ + ‖F (s N) - y‖ := norm_sub_le_norm_sub_add_norm_sub (F δ) (F (s N)) y
    _ < ε / 2 + ε / 2 := add_lt_add (h_sub δ (s N) hδ_pos hδ_lt (hs_pos N) hsN_lt) hFN_lt
    _ = ε := add_halves ε

def semigroupRightHalfPlaneVec {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    (z : ℂ) (hz : 0 ≤ z.re) (x : H) : H :=
  Classical.choose (exists_tendsto_cfcCpow_nhdsGT_zero hadd hpos hnorm1 hcont hz x)

lemma tendsto_cfcCpow_semigroupRightHalfPlaneVec {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x : H) :
    Tendsto (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x) (𝓝[>] 0)
      (𝓝 (semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont z hz x)) :=
  Classical.choose_spec (exists_tendsto_cfcCpow_nhdsGT_zero hadd hpos hnorm1 hcont hz x)

def semigroupRightHalfPlane {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    (z : ℂ) (hz : 0 ≤ z.re) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont z hz
      map_add' := fun x y => by
        have hx := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz x
        have hy := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz y
        have hxy := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz (x + y)
        have hsum := hx.add hy
        have h_eq : (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) (x + y)) =
            fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x + cfcCpow (T 1) (z + (δ : ℂ)) y := by
          ext δ
          exact map_add _ x y
        rw [h_eq] at hxy
        exact tendsto_nhds_unique hxy hsum
      map_smul' := fun c x => by
        have hx := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz x
        have hcx := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz (c • x)
        have hsmul := hx.const_smul c
        have h_eq : (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) (c • x)) =
            fun δ : ℝ => c • cfcCpow (T 1) (z + (δ : ℂ)) x := by
          ext δ
          exact map_smul _ c x
        rw [h_eq] at hcx
        exact tendsto_nhds_unique hcx hsmul }
    1
    (fun x => by
      rw [one_mul]
      have hx := tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz x
      have h_norm : Tendsto (fun δ : ℝ => ‖cfcCpow (T 1) (z + (δ : ℂ)) x‖) (𝓝[>] 0)
          (𝓝 ‖semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont z hz x‖) := hx.norm
      have h_le : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖cfcCpow (T 1) (z + (δ : ℂ)) x‖ ≤ ‖x‖ := by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hw : 0 ≤ (z + (δ : ℂ)).re := by
          simp [Complex.add_re]
          linarith
        calc ‖cfcCpow (T 1) (z + (δ : ℂ)) x‖
            ≤ ‖cfcCpow (T 1) (z + (δ : ℂ))‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
              (norm_cfcCpow_le_one (hpos 1) hnorm1 hw) (norm_nonneg x)
          _ = ‖x‖ := one_mul ‖x‖
      have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto h_norm h_le)

lemma tendsto_cfcCpow_semigroupRightHalfPlane {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x : H) :
    Tendsto (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x) (𝓝[>] 0)
      (𝓝 (semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x)) :=
  tendsto_cfcCpow_semigroupRightHalfPlaneVec hadd hpos hnorm1 hcont hz x

theorem semigroupRightHalfPlane_eq_cfcCpow_of_re_pos {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 < z.re) :
    semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz.le = cfcCpow (T 1) z := by
  ext x
  have h1 := tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz.le x
  have h_add_cont : ContinuousAt (fun δ : ℝ => z + (δ : ℂ)) 0 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  have h_op : ContinuousAt (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ))) 0 :=
    (continuousAt_cfcCpow (hpos 1) hnorm1 (by simpa using hz)).comp h_add_cont
  have h2 : Tendsto (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x) (𝓝[>] 0)
      (𝓝 (cfcCpow (T 1) z x)) := by
    have h_at : ContinuousAt (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) x) 0 :=
      (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.comp h_op
    simpa using h_at.tendsto.mono_left nhdsWithin_le_nhds
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h1 h2

theorem semigroupRightHalfPlane_real_eq {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    (t : ℝ≥0) :
    semigroupRightHalfPlane hadd hpos hnorm1 hcont ((t : ℝ) : ℂ) (by simp) = T t := by
  by_cases ht : 0 < t
  · rw [semigroupRightHalfPlane_eq_cfcCpow_of_re_pos hadd hpos hnorm1 hcont (by simpa using ht),
        semigroup_eq_cfcCpow_of_pos hadd hpos hnorm1 hcont ht]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst ht0
    ext x
    have h1 := tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont
      (z := (((0 : ℝ≥0) : ℝ) : ℂ)) (by simp) x
    have h2 : Tendsto (fun δ : ℝ => T (Real.toNNReal δ) x) (𝓝[>] 0) (𝓝 (T 0 x)) := by
      have h_nn : Continuous Real.toNNReal := continuous_real_toNNReal
      have h_at : ContinuousAt (fun δ : ℝ => T (Real.toNNReal δ) x) 0 :=
        ContinuousAt.comp (g := fun s : ℝ≥0 => T s x) (f := Real.toNNReal)
          ((hcont x).continuousAt) h_nn.continuousAt
      simpa [Real.toNNReal_zero] using h_at.tendsto.mono_left nhdsWithin_le_nhds
    have h_ev : (fun δ : ℝ => cfcCpow (T 1) ((((0 : ℝ≥0) : ℝ) : ℂ) + (δ : ℂ)) x) =ᶠ[𝓝[>] 0]
        fun δ : ℝ => T (Real.toNNReal δ) x := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hδ_nn : 0 < Real.toNNReal δ := Real.toNNReal_pos.mpr hδ
      have h_coe : ((Real.toNNReal δ : ℝ) : ℂ) = (((0 : ℝ≥0) : ℝ) : ℂ) + (δ : ℂ) := by
        simp [Real.coe_toNNReal δ hδ.le]
      rw [semigroup_eq_cfcCpow_of_pos hadd hpos hnorm1 hcont hδ_nn, h_coe]
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique h1 (h2.congr' h_ev.symm)

theorem semigroupRightHalfPlane_add {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z₁ z₂ : ℂ} (hz₁ : 0 ≤ z₁.re) (hz₂ : 0 ≤ z₂.re) :
    semigroupRightHalfPlane hadd hpos hnorm1 hcont (z₁ + z₂)
      (by simp [Complex.add_re]; linarith) =
      (semigroupRightHalfPlane hadd hpos hnorm1 hcont z₁ hz₁).comp
        (semigroupRightHalfPlane hadd hpos hnorm1 hcont z₂ hz₂) := by
  let Z := semigroupRightHalfPlane hadd hpos hnorm1 hcont
  have h_step1 : ∀ (w₁ : ℂ) (hw₁ : 0 < w₁.re) (x : H),
      Z (w₁ + z₂) (by simp [Complex.add_re]; linarith) x =
        cfcCpow (T 1) w₁ (Z z₂ hz₂ x) := by
    intro w₁ hw₁ x
    have hL : Tendsto (fun δ : ℝ => cfcCpow (T 1) ((w₁ + z₂) + (δ : ℂ)) x) (𝓝[>] 0)
        (𝓝 (Z (w₁ + z₂) (by simp [Complex.add_re]; linarith) x)) :=
      tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont _ x
    have hR : Tendsto (fun δ : ℝ => cfcCpow (T 1) w₁ (cfcCpow (T 1) (z₂ + (δ : ℂ)) x)) (𝓝[>] 0)
        (𝓝 (cfcCpow (T 1) w₁ (Z z₂ hz₂ x))) :=
      (cfcCpow (T 1) w₁).continuous.tendsto _ |>.comp
        (tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz₂ x)
    have h_ev : (fun δ : ℝ => cfcCpow (T 1) ((w₁ + z₂) + (δ : ℂ)) x) =ᶠ[𝓝[>] 0]
        fun δ : ℝ => cfcCpow (T 1) w₁ (cfcCpow (T 1) (z₂ + (δ : ℂ)) x) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hw₂_pos : 0 < (z₂ + (δ : ℂ)).re := by
        simp [Complex.add_re]
        linarith
      rw [add_assoc, cfcCpow_add (hpos 1) hw₁ hw₂_pos]
      rfl
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (hL.congr' h_ev) hR
  ext x
  change Z (z₁ + z₂) _ x = Z z₁ hz₁ (Z z₂ hz₂ x)
  have hR : Tendsto (fun δ : ℝ => cfcCpow (T 1) (z₁ + (δ : ℂ)) (Z z₂ hz₂ x)) (𝓝[>] 0)
      (𝓝 (Z z₁ hz₁ (Z z₂ hz₂ x))) :=
    tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz₁ (Z z₂ hz₂ x)
  have hL : Tendsto (fun δ : ℝ => cfcCpow (T 1) ((z₁ + z₂) + (δ : ℂ)) x) (𝓝[>] 0)
      (𝓝 (Z (z₁ + z₂) (by simp [Complex.add_re]; linarith) x)) :=
    tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont _ x
  have h_ev : (fun δ : ℝ => cfcCpow (T 1) ((z₁ + z₂) + (δ : ℂ)) x) =ᶠ[𝓝[>] 0]
      fun δ : ℝ => cfcCpow (T 1) (z₁ + (δ : ℂ)) (Z z₂ hz₂ x) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hw₁_pos : 0 < (z₁ + (δ : ℂ)).re := by
      simp [Complex.add_re]
      linarith
    have hw_sum_pos : 0 < ((z₁ + z₂) + (δ : ℂ)).re := by
      simp [Complex.add_re]
      linarith
    have h_reassoc : (z₁ + z₂) + (δ : ℂ) = (z₁ + (δ : ℂ)) + z₂ := by ring
    rw [← semigroupRightHalfPlane_eq_cfcCpow_of_re_pos hadd hpos hnorm1 hcont hw_sum_pos]
    change Z ((z₁ + z₂) + (δ : ℂ)) _ x = _
    have h_congr : Z ((z₁ + z₂) + (δ : ℂ)) hw_sum_pos.le x =
        Z ((z₁ + (δ : ℂ)) + z₂) (by simp [Complex.add_re] at hw₁_pos ⊢; linarith) x := by
      congr 2
    rw [h_congr, h_step1 (z₁ + (δ : ℂ)) hw₁_pos x]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hL.congr' h_ev) hR

theorem norm_semigroupRightHalfPlane_apply_le {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x : H) :
    ‖semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x‖ ≤ ‖x‖ := by
  have hop : ‖semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x‖
      ≤ ‖semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

theorem semigroupRightHalfPlane_fix {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {Ω : H} (hfix : ∀ t : ℝ≥0, T t Ω = Ω) {z : ℂ} (hz : 0 ≤ z.re) :
    semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz Ω = Ω := by
  have h_cfc_fix : ∀ (w : ℂ), 0 < w.re → cfcCpow (T 1) w Ω = Ω := by
    intro w hw
    have h_ww : ⟪cfcCpow (T 1) w Ω, cfcCpow (T 1) w Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
      rw [inner_cfcCpow_adjoint (T 1) w]
      change ⟪Ω, ((cfcCpow (T 1) (star w)).comp (cfcCpow (T 1) w)) Ω⟫_ℂ = _
      have hw_star : 0 < (star w).re := by simpa using hw
      rw [← cfcCpow_add (hpos 1) hw_star hw]
      have h_sum : star w + w = ((2 * w.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp; ring
        · simp
      rw [h_sum]
      let t₂ : ℝ≥0 := ⟨2 * w.re, by positivity⟩
      have ht₂ : 0 < t₂ := Subtype.mk_lt_mk.mpr (by positivity)
      have h_eq := semigroup_eq_cfcCpow_of_pos hadd hpos hnorm1 hcont ht₂
      change ⟪Ω, cfcCpow (T 1) ((t₂ : ℝ) : ℂ) Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ
      rw [← h_eq, hfix t₂]
    have h_wΩ : ⟪cfcCpow (T 1) w Ω, Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
      have h_an : DifferentiableOn ℂ (fun u : ℂ => ⟪Ω, cfcCpow (T 1) u Ω⟫_ℂ)
          {u : ℂ | 0 < u.re} := by
        intro u hu
        have hd : HasDerivAt (fun ζ : ℂ => ⟪Ω, cfcCpow (T 1) ζ Ω⟫_ℂ)
            ⟪Ω, cfc (dcpowOnReal u) (T 1) Ω⟫_ℂ u := by
          have h1 := ((ContinuousLinearMap.apply ℂ H Ω).hasFDerivAt.comp_hasDerivAt u
            (hasDerivAt_cfcCpow (hpos 1) hnorm1 hu))
          exact (innerSL ℂ Ω).hasFDerivAt.comp_hasDerivAt u h1
        exact hd.differentiableAt.differentiableWithinAt
      have h_open : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
      have h_preconn : IsPreconnected {u : ℂ | 0 < u.re} :=
        (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
      have h_diff_sub : AnalyticOnNhd ℂ (fun u : ℂ => ⟪Ω, cfcCpow (T 1) u Ω⟫_ℂ - ⟪Ω, Ω⟫_ℂ)
          {u : ℂ | 0 < u.re} :=
        h_open.analyticOn_iff_analyticOnNhd.mp
          ((h_an.sub (differentiableOn_const _)).analyticOn h_open)
      have h_real_zero : ∀ s : ℝ, 0 < s →
          ⟪Ω, cfcCpow (T 1) (s : ℂ) Ω⟫_ℂ - ⟪Ω, Ω⟫_ℂ = 0 := by
        intro s hs
        let ts : ℝ≥0 := ⟨s, hs.le⟩
        have hts : 0 < ts := Subtype.mk_lt_mk.mpr hs
        change ⟪Ω, cfcCpow (T 1) ((ts : ℝ) : ℂ) Ω⟫_ℂ - ⟪Ω, Ω⟫_ℂ = 0
        rw [← semigroup_eq_cfcCpow_of_pos hadd hpos hnorm1 hcont hts, hfix ts, sub_self]
      have h_freq : ∃ᶠ u in 𝓝[≠] (1 : ℂ),
          ⟪Ω, cfcCpow (T 1) u Ω⟫_ℂ - ⟪Ω, Ω⟫_ℂ = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin] at hU
        rcases hU with ⟨V, hV_open, h1V, hVU⟩
        rcases Metric.isOpen_iff.mp hV_open 1 h1V with ⟨r, hr_pos, hrV⟩
        let s : ℝ := 1 + r / 2
        have hs_pos : 0 < s := by dsimp [s]; linarith
        have hs_mem_V : (s : ℂ) ∈ V := by
          apply hrV
          rw [Metric.mem_ball, Complex.dist_eq]
          have h_sub : (s : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
          rw [h_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
          linarith
        have hs_ne : (s : ℂ) ≠ 1 := by
          intro h_eq
          have : s = 1 := by exact_mod_cast h_eq
          dsimp [s] at this
          linarith
        exact ⟨(s : ℂ), hVU ⟨hs_mem_V, hs_ne⟩, h_real_zero s hs_pos⟩
      have h_zero_all := h_diff_sub.eqOn_zero_of_preconnected_of_frequently_eq_zero
        h_preconn (by simp : (1 : ℂ) ∈ {u : ℂ | 0 < u.re}) h_freq
      have hw_star : (star w) ∈ {u : ℂ | 0 < u.re} := by simpa using hw
      have h_eval := sub_eq_zero.mp (h_zero_all hw_star)
      rw [inner_cfcCpow_adjoint (T 1) w, h_eval]
    have h_norm_sq : ‖cfcCpow (T 1) w Ω - Ω‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), @norm_sq_eq_re_inner ℂ H _ _ _ (cfcCpow (T 1) w Ω),
          @norm_sq_eq_re_inner ℂ H _ _ _ Ω, h_ww, h_wΩ]
      linarith
    have h_sq0 : ‖cfcCpow (T 1) w Ω - Ω‖ ^ 2 = 0 :=
      le_antisymm h_norm_sq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq0))
  have h1 := tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz Ω
  have h_ev : (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) Ω) =ᶠ[𝓝[>] 0] fun _ : ℝ => Ω := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact h_cfc_fix (z + (δ : ℂ)) (by simp [Complex.add_re]; linarith)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (h1.congr' h_ev) tendsto_const_nhds

theorem inner_semigroupRightHalfPlane_adjoint {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {z : ℂ} (hz : 0 ≤ z.re) (x y : H) :
    ⟪semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x, y⟫_ℂ =
      ⟪x, semigroupRightHalfPlane hadd hpos hnorm1 hcont (star z) (by simpa using hz) y⟫_ℂ := by
  have hx := tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz x
  have hy := tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont
    (z := star z) (by simpa using hz) y
  have hL : Tendsto (fun δ : ℝ => ⟪cfcCpow (T 1) (z + (δ : ℂ)) x, y⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x, y⟫_ℂ) :=
    hx.inner tendsto_const_nhds
  have hR : Tendsto (fun δ : ℝ => ⟪x, cfcCpow (T 1) (star z + (δ : ℂ)) y⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪x, semigroupRightHalfPlane hadd hpos hnorm1 hcont (star z) (by simpa using hz) y⟫_ℂ) :=
    tendsto_const_nhds.inner hy
  have h_ev : (fun δ : ℝ => ⟪cfcCpow (T 1) (z + (δ : ℂ)) x, y⟫_ℂ) =ᶠ[𝓝[>] 0]
      fun δ : ℝ => ⟪x, cfcCpow (T 1) (star z + (δ : ℂ)) y⟫_ℂ := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    have h_star : star (z + (δ : ℂ)) = star z + (δ : ℂ) := by simp
    rw [inner_cfcCpow_adjoint (T 1) (z + (δ : ℂ)), h_star]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hL.congr' h_ev) hR

theorem commute_semigroupRightHalfPlane {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    {B : H →L[ℂ] H} (hB : B.comp (T 1) = (T 1).comp B) {z : ℂ} (hz : 0 ≤ z.re) :
    B.comp (semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz) =
      (semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz).comp B := by
  ext x
  have hL : Tendsto (fun δ : ℝ => B (cfcCpow (T 1) (z + (δ : ℂ)) x)) (𝓝[>] 0)
      (𝓝 (B (semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz x))) :=
    B.continuous.tendsto _ |>.comp
      (tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz x)
  have hR : Tendsto (fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) (B x)) (𝓝[>] 0)
      (𝓝 (semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz (B x))) :=
    tendsto_cfcCpow_semigroupRightHalfPlane hadd hpos hnorm1 hcont hz (B x)
  have h_ev : (fun δ : ℝ => B (cfcCpow (T 1) (z + (δ : ℂ)) x)) =ᶠ[𝓝[>] 0]
      fun δ : ℝ => cfcCpow (T 1) (z + (δ : ℂ)) (B x) := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    exact congrArg (fun L : H →L[ℂ] H => L x) (commute_cfcCpow (hpos 1) hB (z + (δ : ℂ)))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hL.congr' h_ev) hR

def semigroupRightHalfPlaneTotal {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    (z : ℂ) : H →L[ℂ] H :=
  if hz : 0 ≤ z.re then semigroupRightHalfPlane hadd hpos hnorm1 hcont z hz else 0

theorem differentiableOn_semigroupRightHalfPlaneTotal {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x)) :
    DifferentiableOn ℂ (semigroupRightHalfPlaneTotal hadd hpos hnorm1 hcont)
      {z : ℂ | 0 < z.re} := by
  have h_diff : DifferentiableOn ℂ (cfcCpow (T 1)) {z : ℂ | 0 < z.re} := fun z hz =>
    (hasDerivAt_cfcCpow (hpos 1) hnorm1 hz).differentiableAt.differentiableWithinAt
  refine h_diff.congr (fun z hz => ?_)
  have hz' : 0 < z.re := hz
  dsimp [semigroupRightHalfPlaneTotal]
  rw [dite_eq_left hz'.le, semigroupRightHalfPlane_eq_cfcCpow_of_re_pos hadd hpos hnorm1 hcont hz']

theorem continuousOn_semigroupRightHalfPlaneTotal_apply {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hzero : T 0 = ContinuousLinearMap.id ℂ H)
    (hpos : ∀ t : ℝ≥0, 0 ≤ T t)
    (hnorm1 : ‖T 1‖ ≤ 1)
    (hcont : ∀ x : H, Continuous (fun t : ℝ≥0 => T t x))
    (x : H) :
    ContinuousOn (fun z : ℂ => semigroupRightHalfPlaneTotal hadd hpos hnorm1 hcont z x)
      {z : ℂ | 0 ≤ z.re} := by
  intro z₀ hz₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hT0 : T 0 x = x := by rw [hzero]; rfl
  have h_lim_δ : Tendsto (fun t : ℝ≥0 => ‖T t x - x‖) (𝓝 0) (𝓝 0) := by
    have h_fn_cont : Continuous (fun t : ℝ≥0 => ‖T t x - x‖) :=
      ((hcont x).sub (continuous_const (y := x))).norm
    simpa [hT0] using (h_fn_cont.continuousAt (x := (0 : ℝ≥0))).tendsto
  rcases Metric.tendsto_nhds_nhds.mp h_lim_δ (ε / 4) (by positivity) with ⟨η₁, hη₁, h_η₁⟩
  let δ : ℝ≥0 := ⟨η₁ / 2, (half_pos hη₁).le⟩
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := half_pos hη₁
  have hTδ_lt : ‖T δ x - x‖ < ε / 4 := by
    have hd : dist δ 0 < η₁ := by
      change |(η₁ / 2 : ℝ) - 0| < η₁
      rw [sub_zero, abs_of_pos (half_pos hη₁)]
      linarith
    simpa [Real.dist_eq] using h_η₁ hd
  have hz₀_δ_pos : 0 < (z₀ + ((δ : ℝ) : ℂ)).re := by
    have hz₀' : 0 ≤ z₀.re := hz₀
    simp [Complex.add_re]
    linarith
  have h_cfc_cont : ContinuousAt (fun z : ℂ => cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)) x) z₀ := by
    have h1 : ContinuousAt (fun z : ℂ => z + ((δ : ℝ) : ℂ)) z₀ :=
      continuousAt_id.add continuousAt_const
    have h2 : ContinuousAt (fun z : ℂ => cfcCpow (T 1) (z + ((δ : ℝ) : ℂ))) z₀ :=
      ContinuousAt.comp (g := cfcCpow (T 1)) (f := fun z : ℂ => z + ((δ : ℝ) : ℂ))
        (continuousAt_cfcCpow (hpos 1) hnorm1 hz₀_δ_pos) h1
    exact ContinuousAt.comp (g := fun L : H →L[ℂ] H => L x)
      (f := fun z : ℂ => cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)))
      ((ContinuousLinearMap.apply ℂ H x).continuous.continuousAt) h2
  rcases Metric.continuousAt_iff.mp h_cfc_cont (ε / 2) (by positivity) with ⟨η₂, hη₂, h_η₂⟩
  refine ⟨η₂, hη₂, fun z hz h_dist => ?_⟩
  have hz' : 0 ≤ z.re := hz
  have hz₀' : 0 ≤ z₀.re := hz₀
  let Z := semigroupRightHalfPlane hadd hpos hnorm1 hcont
  have h_id_z : ∀ (w : ℂ) (hw : 0 ≤ w.re),
      Z w hw (T δ x) = cfcCpow (T 1) (w + ((δ : ℝ) : ℂ)) x := by
    intro w hw
    have hwδ_pos : 0 < (w + ((δ : ℝ) : ℂ)).re := by
      simp [Complex.add_re]
      linarith
    rw [← semigroupRightHalfPlane_real_eq hadd hpos hnorm1 hcont δ]
    change (Z w hw).comp (Z ((δ : ℝ) : ℂ) (by simp)) x = _
    rw [← semigroupRightHalfPlane_add hadd hpos hnorm1 hcont hw (by simp),
        semigroupRightHalfPlane_eq_cfcCpow_of_re_pos hadd hpos hnorm1 hcont hwδ_pos]
  dsimp [semigroupRightHalfPlaneTotal]
  rw [dite_eq_left hz', dite_eq_left hz₀', dist_eq_norm]
  have h_split : Z z hz' x - Z z₀ hz₀' x =
      Z z hz' (x - T δ x) +
        (cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)) x - cfcCpow (T 1) (z₀ + ((δ : ℝ) : ℂ)) x) +
        Z z₀ hz₀' (T δ x - x) := by
    rw [← h_id_z z hz', ← h_id_z z₀ hz₀', map_sub, map_sub]
    abel
  rw [h_split]
  have h1_le : ‖Z z hz' (x - T δ x)‖ ≤ ‖T δ x - x‖ := by
    rw [norm_sub_rev (T δ x) x]
    exact norm_semigroupRightHalfPlane_apply_le hadd hpos hnorm1 hcont hz' (x - T δ x)
  have h3_le : ‖Z z₀ hz₀' (T δ x - x)‖ ≤ ‖T δ x - x‖ :=
    norm_semigroupRightHalfPlane_apply_le hadd hpos hnorm1 hcont hz₀' (T δ x - x)
  have h2_lt : ‖cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)) x -
      cfcCpow (T 1) (z₀ + ((δ : ℝ) : ℂ)) x‖ < ε / 2 := by
    simpa [dist_eq_norm] using h_η₂ h_dist
  calc ‖Z z hz' (x - T δ x) +
        (cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)) x - cfcCpow (T 1) (z₀ + ((δ : ℝ) : ℂ)) x) +
        Z z₀ hz₀' (T δ x - x)‖
      ≤ ‖Z z hz' (x - T δ x)‖ +
          ‖cfcCpow (T 1) (z + ((δ : ℝ) : ℂ)) x - cfcCpow (T 1) (z₀ + ((δ : ℝ) : ℂ)) x‖ +
          ‖Z z₀ hz₀' (T δ x - x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

omit [CompleteSpace H] in
lemma continuous_semigroup_of_tendsto_zero {T : ℝ≥0 → (H →L[ℂ] H)}
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hnorm : ∀ t : ℝ≥0, ∀ x : H, ‖T t x‖ ≤ ‖x‖)
    (hzero_lim : ∀ x : H, Tendsto (fun t : ℝ≥0 => T t x) (𝓝 0) (𝓝 x)) (x : H) :
    Continuous (fun t : ℝ≥0 => T t x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp (hzero_lim x) ε hε with ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm]
  by_cases hle : t₀ ≤ t
  · let d : ℝ≥0 := t - t₀
    have h_sum : t₀ + d = t := add_tsub_cancel_of_le hle
    have hd_dist : dist d 0 < δ := by
      have h_sub_coe : (d : ℝ) = (t : ℝ) - (t₀ : ℝ) := NNReal.coe_sub hle
      have h_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr hle
      change |(d : ℝ) - 0| < δ
      rw [sub_zero, h_sub_coe, ← abs_of_nonneg h_nn]
      simpa [NNReal.dist_eq, Real.dist_eq] using ht
    have h_step : T t x - T t₀ x = T t₀ (T d x - x) := by
      rw [← h_sum, hadd, ContinuousLinearMap.comp_apply, map_sub]
    rw [h_step]
    exact (hnorm t₀ (T d x - x)).trans_lt (by simpa [dist_eq_norm] using h_δ hd_dist)
  · have hle' : t ≤ t₀ := le_of_not_ge hle
    let d : ℝ≥0 := t₀ - t
    have h_sum : t + d = t₀ := add_tsub_cancel_of_le hle'
    have hd_dist : dist d 0 < δ := by
      have h_sub_coe : (d : ℝ) = (t₀ : ℝ) - (t : ℝ) := NNReal.coe_sub hle'
      have h_nn : 0 ≤ (t₀ : ℝ) - (t : ℝ) := sub_nonneg.mpr hle'
      change |(d : ℝ) - 0| < δ
      rw [sub_zero, h_sub_coe, ← abs_of_nonneg h_nn, abs_sub_comm]
      simpa [NNReal.dist_eq, Real.dist_eq] using ht
    have h_step : T t x - T t₀ x = -(T t (T d x - x)) := by
      rw [← h_sum, hadd, ContinuousLinearMap.comp_apply, map_sub, neg_sub]
    rw [h_step, norm_neg]
    exact (hnorm t (T d x - x)).trans_lt (by simpa [dist_eq_norm] using h_δ hd_dist)

end OperatorCFC

end OperatorHolomorphicSemigroup


end QFT
