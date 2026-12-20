import Mathlib

/-!
# QF-32 · Normal-threshold jump of the scalar equal-mass bubble

Use the Feynman-parameter representation of the scalar bubble, with the
overall loop normalization removed. For timelike s > 4m² the two logarithm
prescriptions differ by 2πi precisely between the two threshold roots.
The regulated jump is uniformly bounded, so integrating gives the
equal-mass phase-space factor sqrt(1−4m²/s). The Lorentzian loop integral
reduction to this Feynman-parameter representation and general cuts
remain separate.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- Invariant scalar Feynman denominator after the equal-mass bubble is combined. -/
def scalarBubbleDenominator (m s x : ℝ) : ℝ := m^2 - s * x * (1 - x)

/-- Positive symmetric regulator decreasing to zero. -/
noncomputable def scalarBubbleRegulator (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Upper-minus-lower boundary prescription for the complex logarithm. -/
noncomputable def scalarBubbleLogJump (y : ℝ) (n : ℕ) : ℂ :=
  Complex.log ⟨y, scalarBubbleRegulator n⟩ - Complex.log ⟨y, -scalarBubbleRegulator n⟩

private theorem scalar_bubble_complex_mk (x y : ℝ) :
    (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The real parts cancel exactly at finite regulator. -/
theorem scalar_bubble_logJump_phase (y : ℝ) (n : ℕ) :
    scalarBubbleLogJump y n =
      (↑(2 * Complex.arg ⟨y, scalarBubbleRegulator n⟩) : ℂ) * I := by
  let z : ℂ := ⟨y, scalarBubbleRegulator n⟩
  have hz : z.arg ≠ Real.pi := by
    intro h
    have hzero := (Complex.arg_eq_pi_iff.mp h).2
    change scalarBubbleRegulator n = 0 at hzero
    exact (by unfold scalarBubbleRegulator; positivity : 0 < scalarBubbleRegulator n).ne' hzero
  change Complex.log z - Complex.log (conj z) = _
  rw [Complex.log_conj z hz]
  simp only [Complex.log, map_add, conj_ofReal, map_mul, conj_I, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- Pointwise boundary jump away from a Feynman-parameter threshold root. -/
theorem scalar_bubble_logJump_pointwise (y : ℝ) (hy : y ≠ 0) :
    Tendsto (scalarBubbleLogJump y) atTop (𝓝 (if y < 0 then (2 * Real.pi : ℂ) * I else 0)) := by
  let z (n : ℕ) : ℂ := ⟨y, scalarBubbleRegulator n⟩
  have hreg : Tendsto scalarBubbleRegulator atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hPath : Tendsto z atTop (𝓝 (y : ℂ)) := by
    have hzC : Continuous (fun ε : ℝ => (⟨y, ε⟩ : ℂ)) := by
      simp_rw [scalar_bubble_complex_mk]
      fun_prop
    exact (hzC.continuousAt (x := 0)).tendsto.comp hreg
  have hArg : Tendsto (fun n => Complex.arg (z n)) atTop (𝓝 (if y < 0 then Real.pi else 0)) := by
    by_cases hneg : y < 0
    · rw [if_pos hneg]
      have hWithin : Tendsto z atTop (𝓝[{ w : ℂ | 0 ≤ w.im }] (y : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hPath, Eventually.of_forall fun n =>
          by simp only [mem_setOf_eq, z, scalarBubbleRegulator]; positivity⟩
      exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simpa using hneg) (Complex.ofReal_im y)).comp hWithin
    · have hp := lt_of_le_of_ne (le_of_not_gt hneg) hy.symm
      rw [if_neg hneg, ← Complex.arg_ofReal_of_nonneg hp.le]
      exact (Complex.continuousAt_arg (Or.inl (by simpa using hp))).tendsto.comp hPath
  have hCont : Continuous (fun u : ℝ => (↑(2 * u) : ℂ) * I) := by fun_prop
  have hLim := hCont.continuousAt.tendsto.comp hArg
  have hPhase : scalarBubbleLogJump y = (fun n => (↑(2 * (z n).arg) : ℂ) * I) :=
    funext (scalar_bubble_logJump_phase y)
  rw [hPhase]
  by_cases hneg : y < 0 <;>
    simpa [Function.comp_def, hneg] using hLim

/-- The integrated regulated log jump tends to the equal-mass two-body cut above threshold. -/
theorem scalar_bubble_normal_cut (m s : ℝ) (hm : 0 < m) (hs : 4 * m^2 < s) :
    Tendsto (fun n : ℕ => ∫ x in Icc (0 : ℝ) 1,
      scalarBubbleLogJump (scalarBubbleDenominator m s x) n) atTop
      (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * m^2 / s) : ℝ) : ℂ) * I)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let d := Real.sqrt (1 - 4 * m^2 / s)
  let a := (1 - d) / 2
  let b := (1 + d) / 2
  let c : ℂ := (2 * Real.pi : ℂ) * I
  have hsp : 0 < s := (by positivity : 0 < 4 * m^2).trans hs
  have hdp : 0 < 1 - 4 * m^2 / s := sub_pos.mpr ((div_lt_one hsp).mpr hs)
  have hd : 0 < d := Real.sqrt_pos.2 hdp
  have hdsq : d^2 = 1 - 4 * m^2 / s := Real.sq_sqrt hdp.le
  have hd1 : d ≤ 1 := by
    dsimp [d]
    simpa using Real.sqrt_le_sqrt (sub_le_self 1 (by positivity : 0 ≤ 4 * m^2 / s))
  have hab : a < b := by dsimp [a, b]; linarith
  have hIn : Ioo a b ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
  have hFactor (x : ℝ) : scalarBubbleDenominator m s x = s * ((x - a) * (x - b)) := by
    have hScale : s * d^2 = s - 4 * m^2 := by rw [hdsq]; field_simp
    dsimp [scalarBubbleDenominator, a, b]
    linear_combination hScale / 4
  have hNeg (x : ℝ) : scalarBubbleDenominator m s x < 0 ↔ x ∈ Ioo a b := by
    rw [hFactor, mul_neg_iff]
    simp only [hsp, hsp.not_gt, false_and, or_false, true_and, mul_neg_iff,
      sub_neg, sub_pos, mem_Ioo]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2⟩
      · exact False.elim (lt_asymm hab (h.2.trans h.1))
    · exact Or.inl
  have hAvoid (e : ℝ) : ∀ᵐ x ∂μ, x ≠ e :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hPhaseNorm (n : ℕ) (x : ℝ) : ‖scalarBubbleLogJump (scalarBubbleDenominator m s x) n‖ ≤
      2 * Real.pi := by
    rw [scalar_bubble_logJump_phase, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (by norm_num)
  have hDCT : Tendsto (fun n : ℕ => ∫ x, scalarBubbleLogJump (scalarBubbleDenominator m s x) n ∂μ)
      atTop (𝓝 (∫ x, (Ioo a b).indicator (fun _ => c) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Real.pi : ℝ)) ?_
      (integrable_const _) (fun n => Eventually.of_forall (hPhaseNorm n)) ?_
    · intro n
      simp_rw [scalar_bubble_logJump_phase]
      have hMeas : Measurable (fun x : ℝ => (⟨scalarBubbleDenominator m s x, scalarBubbleRegulator n⟩ : ℂ)) :=
        by simp_rw [scalar_bubble_complex_mk, scalarBubbleDenominator]; fun_prop
      exact (((measurable_const.mul (Complex.measurable_arg.comp hMeas)).complex_ofReal).mul_const I).aestronglyMeasurable
    · filter_upwards [hAvoid a, hAvoid b] with x ha hb
      have hNZ : scalarBubbleDenominator m s x ≠ 0 := by
        rw [hFactor]
        exact mul_ne_zero hsp.ne' (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
      simpa [hNeg, c, indicator_apply] using
        scalar_bubble_logJump_pointwise (scalarBubbleDenominator m s x) hNZ
  rw [integral_indicator_const _ measurableSet_Ioo,
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIn,
    Real.volume_real_Ioo_of_le hab.le] at hDCT
  have hWidth : b - a = d := by dsimp [b, a]; ring
  rw [hWidth] at hDCT
  convert hDCT using 1
  simp [c, Complex.real_smul, Complex.ofReal_mul, d]
  <;> ring

theorem scalarBubbleRegulator_pos (n : ℕ) : 0 < scalarBubbleRegulator n := by
  unfold scalarBubbleRegulator
  positivity

end Coelestis.QuantumFieldTheory
