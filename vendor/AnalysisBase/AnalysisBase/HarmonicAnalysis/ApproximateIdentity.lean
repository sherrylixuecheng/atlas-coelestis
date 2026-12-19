import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative Gaussian approximate identities

This module contains the Euclidean, non-problem-specific estimates used to quantify convergence
of the normalized heat kernel to the identity.  The kernel itself is passed explicitly by the
Landau-damping layer; the constants and analytic argument belong here because they depend only on
Euclidean dimension and Sobolev order.
-/

open MeasureTheory

namespace FunctionSpaces

/-- A fixed Gaussian moment constant controlling the first moment of a heat kernel together with
the polynomial bracket of order `q`.  It is deliberately an explicit finite upper bound rather
than an unevaluated moment integral. -/
noncomputable def heatMomentConst (d : ℕ) (q : ℝ) : ℝ :=
  1 + 2 * Real.exp ((2 * q + 1) ^ 2 / 2) *
    (Real.pi / (1 / 2 : ℝ)) ^ ((d : ℝ) / 2)

/-- The Gaussian moment constant is strictly positive. -/
theorem heatMomentConst_pos (d : ℕ) (q : ℝ) : 0 < heatMomentConst d q := by
  rw [heatMomentConst]
  have hpi : 0 < Real.pi / (1 / 2 : ℝ) := by positivity
  positivity

/-- A polynomial bracket and one power of the radius are absorbed by a weaker Gaussian. -/
theorem gaussian_bracket_mul_norm_le {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (w : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)
      ≤ 2 * Real.exp ((2 * q + 1) ^ 2 / 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  let r := ‖w‖
  have hr : 0 ≤ r := norm_nonneg w
  have hlin : 1 + 2 * r ≤ Real.exp (2 * r) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * r)
  have hsq : 1 + 4 * r ^ 2 ≤ Real.exp (4 * r) := by
    calc
      1 + 4 * r ^ 2 ≤ (1 + 2 * r) ^ 2 := by nlinarith
      _ ≤ (Real.exp (2 * r)) ^ 2 := by nlinarith [Real.exp_pos (2 * r)]
      _ = Real.exp (4 * r) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hbracket : (1 + 4 * r ^ 2) ^ (q / 2) ≤ Real.exp (2 * q * r) := by
    calc
      (1 + 4 * r ^ 2) ^ (q / 2) ≤ (Real.exp (4 * r)) ^ (q / 2) :=
        Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = Real.exp (2 * q * r) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hnormexp : r ≤ Real.exp r :=
    le_trans (by linarith : r ≤ r + 1) (Real.add_one_le_exp r)
  have hyoung : -r ^ 2 + (2 * q + 1) * r
      ≤ (2 * q + 1) ^ 2 / 2 - r ^ 2 / 2 := by
    nlinarith [sq_nonneg (r - (2 * q + 1))]
  change Real.exp (-r ^ 2) * (1 + 4 * r ^ 2) ^ (q / 2) * (2 * r) ≤ _
  calc
    Real.exp (-r ^ 2) * (1 + 4 * r ^ 2) ^ (q / 2) * (2 * r)
        ≤ Real.exp (-r ^ 2) * Real.exp (2 * q * r) * (2 * r) := by gcongr
    _ ≤ Real.exp (-r ^ 2) * Real.exp (2 * q * r) * (2 * Real.exp r) := by gcongr
    _ = 2 * Real.exp (-r ^ 2 + (2 * q + 1) * r) := by
      rw [← Real.exp_add]
      calc
        Real.exp (-r ^ 2 + 2 * q * r) * (2 * Real.exp r)
            = 2 * (Real.exp (-r ^ 2 + 2 * q * r) * Real.exp r) := by ring
        _ = 2 * Real.exp ((-r ^ 2 + 2 * q * r) + r) := by rw [← Real.exp_add]
        _ = 2 * Real.exp (-r ^ 2 + (2 * q + 1) * r) := by
          congr 2
          ring
    _ ≤ 2 * Real.exp ((2 * q + 1) ^ 2 / 2 - r ^ 2 / 2) := by gcongr
    _ = 2 * Real.exp ((2 * q + 1) ^ 2 / 2) *
        Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
      calc
        2 * Real.exp ((2 * q + 1) ^ 2 / 2 - r ^ 2 / 2)
            = 2 * Real.exp ((2 * q + 1) ^ 2 / 2 + (-(1 / 2 : ℝ) * r ^ 2)) := by
              congr 2
              ring
        _ = 2 * (Real.exp ((2 * q + 1) ^ 2 / 2) *
            Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by rw [Real.exp_add]
        _ = 2 * Real.exp ((2 * q + 1) ^ 2 / 2) *
            Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by ring

/-- The scale-one Gaussian moment is bounded by `heatMomentConst`.  This is the analytic core of
the heat-kernel estimate; the proof absorbs both the real bracket power and the extra norm into a
slightly weaker Gaussian. -/
theorem integral_gaussian_bracket_mul_norm_le (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ w : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖))
      ≤ heatMomentConst d q := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgauss : Integrable (fun w : E => Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : E)).norm
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    norm_num [Complex.mul_re]
    change ((↑‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
    rw [pow_two, Complex.mul_re]
    norm_num
    ring
  have hpoint : ∀ w : E,
      Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)
        ≤ 2 * Real.exp ((2 * q + 1) ^ 2 / 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
    gaussian_bracket_mul_norm_le hq
  have hupper : Integrable (fun w : E =>
      2 * Real.exp ((2 * q + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) :=
    hgauss.const_mul _
  have hmoment : Integrable (fun w : E =>
      Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)) := by
    apply hupper.mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpoint w
  have hle := integral_mono hmoment hupper hpoint
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (by norm_num),
    finrank_euclideanSpace_fin] at hle
  rw [heatMomentConst]
  linarith

/-- Integrability companion to `integral_gaussian_bracket_mul_norm_le`. -/
theorem integrable_gaussian_bracket_mul_norm (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgauss : Integrable (fun w : E => Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : E)).norm
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    norm_num [Complex.mul_re]
    change ((↑‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
    rw [pow_two, Complex.mul_re]
    norm_num
    ring
  have hupper : Integrable (fun w : E =>
      2 * Real.exp ((2 * q + 1) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) :=
    hgauss.const_mul _
  apply hupper.mono' (by fun_prop)
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity)]
  exact gaussian_bracket_mul_norm_le hq w

/-- A dimension-uniform normalized Euclidean heat-kernel first-moment estimate.  The kernel is
written out rather than given a new name, so a downstream project can instantiate this theorem by
unfolding its own normalized heat-kernel definition. -/
theorem integral_normalizedHeatKernel_bracket_mul_norm_le {d : ℕ} {ε q : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) :
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖ξ‖ ^ 2) / (4 * ε ^ 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (q / 2) * ‖ξ‖)
      ≤ heatMomentConst d q * ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → ℝ := fun ξ =>
    (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖ξ‖ ^ 2) / (4 * ε ^ 2)) *
      (1 + ‖ξ‖ ^ 2) ^ (q / 2) * ‖ξ‖
  have ha : 0 < 2 * ε := by positivity
  have hbase : 0 < 4 * Real.pi * ε ^ 2 := by positivity
  have hnorm : (2 * ε) ^ d * (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2)
      = Real.pi ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hbase,
      Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add]
    congr 1
    rw [show 4 * Real.pi * ε ^ 2 = (2 * ε) ^ 2 * Real.pi by ring,
      Real.log_mul (pow_ne_zero 2 ha.ne') Real.pi_ne_zero, Real.log_pow]
    ring
  have hpile : Real.pi ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd0) (by norm_num))
  have hchange : (∫ ξ : E, F ξ) = (2 * ε) ^ d * ∫ w : E, F ((2 * ε) • w) := by
    have hdil := Measure.integral_comp_smul (volume : Measure E) F (2 * ε)
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha d)), smul_eq_mul] at hdil
    rw [hdil]
    field_simp
  have hpoint : ∀ w : E,
      (2 * ε) ^ d * F ((2 * ε) • w)
        ≤ ε * (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) *
          (2 * ‖w‖)) := by
    intro w
    have hw : 0 ≤ ‖w‖ := norm_nonneg w
    have heps0 : 0 ≤ ε := hε.le
    have hepssq : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
    have hbrbase : 1 + ‖(2 * ε) • w‖ ^ 2 ≤ 1 + 4 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      nlinarith [sq_nonneg ‖w‖]
    have hbr : (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2)
        ≤ (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) :=
      Real.rpow_le_rpow (by positivity) hbrbase (by positivity)
    have hexp : Real.exp (-(‖(2 * ε) • w‖ ^ 2) / (4 * ε ^ 2))
        = Real.exp (-‖w‖ ^ 2) := by
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      field_simp
      ring
    dsimp [F]
    rw [hexp]
    calc
      (2 * ε) ^ d *
          (((4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) *
            (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2)) * ‖(2 * ε) • w‖)
          = ((2 * ε) ^ d * (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2)) *
              Real.exp (-‖w‖ ^ 2) * (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2) *
              ‖(2 * ε) • w‖ := by ring
      _ = Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) *
          (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2) * ‖(2 * ε) • w‖ := by rw [hnorm]
      _ ≤ 1 * Real.exp (-‖w‖ ^ 2) *
              (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * ‖(2 * ε) • w‖ := by gcongr
      _ = ε * (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) *
          (2 * ‖w‖)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        ring
  have hmoment := integrable_gaussian_bracket_mul_norm d hq
  have hupper : Integrable (fun w : E => ε *
      (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖))) :=
    hmoment.const_mul ε
  have hnonneg : 0 ≤ᵐ[volume] fun w : E => (2 * ε) ^ d * F ((2 * ε) • w) := by
    filter_upwards with w
    dsimp [F]
    positivity
  have hle : (∫ w : E, (2 * ε) ^ d * F ((2 * ε) • w))
      ≤ ∫ w : E, ε *
        (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)) :=
    integral_mono_of_nonneg hnonneg hupper (Filter.Eventually.of_forall hpoint)
  rw [← integral_const_mul] at hchange
  change (∫ ξ : E, F ξ) ≤ heatMomentConst d q * ε
  rw [hchange]
  calc
    (∫ w : E, (2 * ε) ^ d * F ((2 * ε) • w))
        ≤ ∫ w : E, ε *
          (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)) := hle
    _ = ε * ∫ w : E,
          Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖) :=
      by rw [integral_const_mul]
    _ ≤ ε * heatMomentConst d q := by gcongr; exact integral_gaussian_bracket_mul_norm_le d hq
    _ = heatMomentConst d q * ε := by ring

/-- Integrability companion to `integral_normalizedHeatKernel_bracket_mul_norm_le`. -/
theorem integrable_normalizedHeatKernel_bracket_mul_norm {d : ℕ} {ε q : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖ξ‖ ^ 2) / (4 * ε ^ 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (q / 2) * ‖ξ‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → ℝ := fun ξ =>
    (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖ξ‖ ^ 2) / (4 * ε ^ 2)) *
      (1 + ‖ξ‖ ^ 2) ^ (q / 2) * ‖ξ‖
  have ha : 0 < 2 * ε := by positivity
  have hmoment := integrable_gaussian_bracket_mul_norm d hq
  have hupper : Integrable (fun w : E =>
      ((4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * ε) *
        (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖))) :=
    hmoment.const_mul _
  have hcomp : Integrable (fun w : E => F ((2 * ε) • w)) := by
    have hbaseCont : Continuous (fun w : E => 1 + ‖(2 * ε) • w‖ ^ 2) := by fun_prop
    have hpowCont : Continuous (fun w : E => (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2)) :=
      hbaseCont.rpow_const (fun w => Or.inl (by positivity))
    have hFCont : Continuous (fun w : E => F ((2 * ε) • w)) := by
      dsimp [F]
      fun_prop
    apply hupper.mono' hFCont.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    have hbrbase : 1 + ‖(2 * ε) • w‖ ^ 2 ≤ 1 + 4 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      have hepssq : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
      nlinarith [sq_nonneg ‖w‖]
    have hbr : (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2)
        ≤ (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) :=
      Real.rpow_le_rpow (by positivity) hbrbase (by positivity)
    have hexp : Real.exp (-(‖(2 * ε) • w‖ ^ 2) / (4 * ε ^ 2))
        = Real.exp (-‖w‖ ^ 2) := by
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      field_simp
      ring
    dsimp [F]
    rw [hexp]
    calc
      (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) *
          (1 + ‖(2 * ε) • w‖ ^ 2) ^ (q / 2) * ‖(2 * ε) • w‖
          ≤ (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) *
              (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * ‖(2 * ε) • w‖ := by gcongr
      _ = ((4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * ε) *
          (Real.exp (-‖w‖ ^ 2) * (1 + 4 * ‖w‖ ^ 2) ^ (q / 2) * (2 * ‖w‖)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        ring
  change Integrable F
  exact (MeasureTheory.integrable_comp_smul_iff (volume : Measure E) F ha.ne').mp hcomp

end FunctionSpaces
