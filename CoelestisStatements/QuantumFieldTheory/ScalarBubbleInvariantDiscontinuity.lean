import CoelestisStatements.QuantumFieldTheory.ScalarBubbleHolomorphic
import CoelestisStatements.QuantumFieldTheory.ScalarBubblePhaseSpace
import CoelestisStatements.QuantumFieldTheory.UnequalMassBubbleCut

/-!
# QF-32 · Discontinuity in external invariant energy

An imaginary part ε of the external invariant induces the
parameter-dependent denominator regulator ε x (1−x). For positive ε the
two conjugate logarithms have cancelling real parts, leaving a bounded
argument difference. The integrated jump agrees in the limit with the
constant-width parameter jump and hence with the equal-mass two-body
phase-space factor. The starting amplitude is the analytic continuation
of the subtracted radial bubble.
Human route: Cutkosky's cutting rule,
https://doi.org/10.1103/PhysRevLett.10.132.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

private noncomputable def bubbleSymmetricJump (y ε : ℝ) : ℂ :=
  Complex.log ⟨y, ε⟩ - Complex.log ⟨y, -ε⟩

private theorem bubble_symmetric_jump_arg (y ε : ℝ) (hε : 0 < ε) :
    bubbleSymmetricJump y ε =
      ((2 * Complex.arg (⟨y, ε⟩ : ℂ) : ℝ) : ℂ) * I := by
  let z : ℂ := ⟨y, ε⟩
  have hNe : z.arg ≠ Real.pi := fun h => hε.ne' (Complex.arg_eq_pi_iff.mp h).2
  change Complex.log z - Complex.log (conj z) = _
  rw [Complex.log_conj z hNe]
  simp only [Complex.log, map_add, conj_ofReal, map_mul, conj_I, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

private theorem bubble_symmetric_jump_norm (y ε : ℝ) (hε : 0 < ε) :
    ‖bubbleSymmetricJump y ε‖ ≤ 2 * Real.pi := by
  rw [bubble_symmetric_jump_arg y ε hε, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (by norm_num)

private theorem bubble_arg_approach (y : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => Complex.arg (⟨y, ε n⟩ : ℂ)) atTop
      (𝓝 (if y < 0 then Real.pi else if y = 0 then Real.pi / 2 else 0)) := by
  let f (v : ℝ) : ℂ := ⟨y, v⟩
  have hf : Continuous f := by
    have he (v : ℝ) : f v = (y : ℂ) + (v : ℂ) * I := by
      apply Complex.ext <;> simp [f, Complex.mul_re, Complex.mul_im]
    rw [show f = (fun v : ℝ => (y : ℂ) + (v : ℂ) * I) from funext he]
    fun_prop
  have hf0 : f 0 = (y : ℂ) := by apply Complex.ext <;> simp [f]
  have hPath : Tendsto (fun n => f (ε n)) atTop (𝓝 (y : ℂ)) := by
    simpa only [Function.comp_def, hf0] using (hf.continuousAt (x := 0)).tendsto.comp hLim
  rcases lt_trichotomy y 0 with hn | hz | hp
  · rw [if_pos hn]
    have hWithin : Tendsto (fun n => f (ε n)) atTop (𝓝[{z : ℂ | 0 ≤ z.im}] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hPath, Eventually.of_forall fun n => (hε n).le⟩
    exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (by simpa using hn) (Complex.ofReal_im y)).comp hWithin
  · subst y
    simp only [lt_irrefl, if_false, if_true]
    exact tendsto_const_nhds.congr (fun n => (Complex.arg_eq_pi_div_two_iff.mpr
      ⟨rfl, hε n⟩).symm)
  · rw [if_neg hp.not_gt, if_neg hp.ne', ← Complex.arg_ofReal_of_nonneg hp.le]
    exact (Complex.continuousAt_arg (Or.inl (by simpa using hp))).tendsto.comp hPath

private theorem bubble_jump_approach (y : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => bubbleSymmetricJump y (ε n)) atTop
      (𝓝 ((↑(2 * (if y < 0 then Real.pi else if y = 0 then Real.pi / 2 else 0)) : ℂ) * I)) := by
  have hC : Continuous (fun u : ℝ => ((2 * u : ℝ) : ℂ) * I) := by fun_prop
  have h := hC.continuousAt.tendsto.comp (bubble_arg_approach y ε hε hLim)
  exact h.congr (fun n => (bubble_symmetric_jump_arg y (ε n) (hε n)).symm)

private theorem bubble_parameter_edge (m s ε x : ℝ) :
    scalarBubbleComplexDenominator m ⟨s, ε⟩ x =
      ⟨scalarBubbleDenominator m s x, -(ε * (x * (1 - x)))⟩ := by
  apply Complex.ext <;>
    simp [scalarBubbleComplexDenominator, scalarBubbleDenominator, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_pow] <;>
    ring

private theorem bubble_edge_integrable (m s ε : ℝ) (hm : 0 < m) (hε : ε ≠ 0) :
    IntegrableOn
      (fun x => Complex.log ((m ^ 2 : ℝ) : ℂ) -
        Complex.log (scalarBubbleComplexDenominator m ⟨s, ε⟩ x)) (Icc (0 : ℝ) 1) := by
  have hd : Continuous (scalarBubbleComplexDenominator m ⟨s, ε⟩) := by
    unfold scalarBubbleComplexDenominator
    fun_prop
  apply ContinuousOn.integrableOn_Icc
  apply continuousOn_const.sub
  apply hd.continuousOn.clog
  intro x _
  rw [bubble_parameter_edge, Complex.mem_slitPlane_iff]
  by_cases hq : x * (1 - x) = 0
  · left
    change 0 < scalarBubbleDenominator m s x
    have he : scalarBubbleDenominator m s x = m ^ 2 := by
      unfold scalarBubbleDenominator
      rw [mul_assoc, hq, mul_zero, sub_zero]
    rw [he]
    positivity
  · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hε hq))

set_option maxHeartbeats 800000 in
/-- Upper-minus-lower boundary jump of the analytic bubble at external
invariant s, with arbitrary positive regulator sequence tending to zero. -/
theorem scalar_bubble_external_invariant_cut (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => scalarBubbleAnalytic m ⟨s, ε n⟩ - scalarBubbleAnalytic m ⟨s, -ε n⟩)
      atTop (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s) : ℝ) : ℂ) * I)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let q (x : ℝ) := x * (1 - x)
  let y (x : ℝ) := scalarBubbleDenominator m s x
  let J (n : ℕ) (x : ℝ) := bubbleSymmetricJump (y x) (ε n * q x)
  let R (n : ℕ) (x : ℝ) := scalarBubbleLogJump (y x) n
  have hreg : Tendsto scalarBubbleRegulator atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hregPos (n : ℕ) : 0 < scalarBubbleRegulator n := by unfold scalarBubbleRegulator; positivity
  have hAE : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)),
      ae_restrict_of_ae h0, ae_restrict_of_ae h1] with x hx hx0 hx1
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have hFormula (n : ℕ) (x : ℝ) :
      (Complex.log ((m ^ 2 : ℝ) : ℂ) - Complex.log (scalarBubbleComplexDenominator m ⟨s, ε n⟩ x)) -
        (Complex.log ((m ^ 2 : ℝ) : ℂ) - Complex.log (scalarBubbleComplexDenominator m ⟨s, -ε n⟩ x)) =
      J n x := by
    simp only [bubble_parameter_edge, neg_mul, neg_neg, J, y, q, bubbleSymmetricJump]
    ring
  have hJ (n : ℕ) : Integrable (J n) μ := by
    have h := (bubble_edge_integrable m s (ε n) hm (hε n).ne').sub
      (bubble_edge_integrable m s (-ε n) hm (neg_ne_zero.mpr (hε n).ne'))
    exact h.congr (ae_of_all μ (hFormula n))
  have hR (n : ℕ) : Integrable (R n) μ := by
    have hC : Continuous (fun x : ℝ => (⟨y x, scalarBubbleRegulator n⟩ : ℂ)) := by
      have he (x : ℝ) : (⟨y x, scalarBubbleRegulator n⟩ : ℂ) =
          (y x : ℂ) + (scalarBubbleRegulator n : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      simp_rw [he, y, scalarBubbleDenominator]
      fun_prop
    have hM : AEStronglyMeasurable (R n) μ := by
      change AEStronglyMeasurable (fun x => bubbleSymmetricJump (y x) (scalarBubbleRegulator n)) μ
      simp_rw [bubble_symmetric_jump_arg _ _ (hregPos n)]
      exact (((measurable_const.mul (Complex.measurable_arg.comp hC.measurable)).complex_ofReal).mul_const I).aestronglyMeasurable
    refine (integrable_const (2 * Real.pi : ℝ)).mono' hM ?_
    exact ae_of_all μ fun x => bubble_symmetric_jump_norm (y x) _ (hregPos n)
  have hDiff : Tendsto (fun n => ∫ x, J n x - R n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℂ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (4 * Real.pi : ℝ))
      (fun n => ((hJ n).sub (hR n)).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [hAE] with x hx
      have hqx : 0 < q x := mul_pos hx.1 (sub_pos.mpr hx.2)
      have ha := bubble_symmetric_jump_norm (y x) (ε n * q x) (mul_pos (hε n) hqx)
      have hb := bubble_symmetric_jump_norm (y x) (scalarBubbleRegulator n) (hregPos n)
      exact (norm_sub_le _ _).trans (show ‖J n x‖ + ‖R n x‖ ≤ 4 * Real.pi by
        change ‖bubbleSymmetricJump (y x) (ε n * q x)‖ +
          ‖bubbleSymmetricJump (y x) (scalarBubbleRegulator n)‖ ≤ _
        linarith)
    · filter_upwards [hAE] with x hx
      have hqx : 0 < q x := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hqLim : Tendsto (fun n => ε n * q x) atTop (𝓝 0) := by
        simpa using hLim.mul_const (q x)
      have ha := bubble_jump_approach (y x) (fun n => ε n * q x)
        (fun n => mul_pos (hε n) hqx) hqLim
      have hb := bubble_jump_approach (y x) scalarBubbleRegulator hregPos hreg
      change Tendsto (fun n => J n x - R n x) atTop (𝓝 0)
      simpa only [J, R, scalarBubbleLogJump, bubbleSymmetricJump, sub_self] using ha.sub hb
  have hRef := scalar_bubble_normal_cut m s hm hs
  have hSum := hDiff.add hRef
  simp only [zero_add] at hSum
  refine hSum.congr fun n => ?_
  change (∫ x, J n x - R n x ∂μ) + (∫ x, R n x ∂μ) = _
  rw [integral_sub (hJ n) (hR n), sub_add_cancel]
  unfold scalarBubbleAnalytic
  rw [← integral_sub (bubble_edge_integrable m s (ε n) hm (hε n).ne')
    (bubble_edge_integrable m s (-ε n) hm (neg_ne_zero.mpr (hε n).ne'))]
  exact integral_congr_ae (ae_of_all μ (fun x => (hFormula n x).symm))

/-- The jump in the external invariant at s = E² equals the
positive-energy two-body shell integral with the normalization of the
subtracted bubble. -/
theorem scalar_bubble_external_cut_eq_shell (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n =>
      scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ - scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩)
      atTop (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I)) := by
  have hs : 4 * m ^ 2 < E ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hE) (show 0 < E + 2 * m by linarith)]
  have hEq := tendsto_nhds_unique (scalar_bubble_normal_cut m (E ^ 2) hm hs)
    (scalar_bubble_jump_eq_two_body_cut m E k e₁ e₂ hm hE h)
  dsimp only
  rw [← hEq]
  exact scalar_bubble_external_invariant_cut m (E ^ 2) hm hs ε hε hLim

theorem scalar_bubble_cut_phase_space_positive (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (hk : 0 < k) :
    0 < twoBodyCutAngularIntegral k e₁ e₂
      (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
        Real.sqrt (r ^ 2 + m ^ 2) - E) k) := by
  have hformula := two_body_cut_angular_integral m m E k e₁ e₂ h hk
  dsimp only at hformula
  rw [hformula]
  obtain ⟨_, he₁, he₂, hsum, _, _⟩ := h
  have hEp : 0 < E := by linarith
  positivity

theorem scalar_bubble_cut_limit_coefficient_ne_zero (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (hk : 0 < k) :
    ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂
      (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
        Real.sqrt (r ^ 2 + m ^ 2) - E) k) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  have hpos := scalar_bubble_cut_phase_space_positive m E k e₁ e₂ hm hE h hk
  have hreal : 0 < (4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂
      (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
        Real.sqrt (r ^ 2 + m ^ 2) - E) k) := by positivity
  exact mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hreal)) (by norm_num)

theorem scalar_bubble_external_cut_nontrivial (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hk : 0 < k) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n => scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ -
      scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩) atTop
      (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I)) ∧
      ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I) ≠ 0 := by
  dsimp only
  exact ⟨scalar_bubble_external_cut_eq_shell m E k e₁ e₂ hm hE h ε hε hLim,
    scalar_bubble_cut_limit_coefficient_ne_zero m E k e₁ e₂ hm hE h hk⟩

theorem scalar_bubble_unequal_mass_threshold_assembly (m₁ m₂ s : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (unequalBubbleDiscLimit m₁ m₂ s)) ∧
      Continuous (unequalBubbleDiscLimit m₁ m₂) := by
  exact ⟨unequal_bubble_disc_tendsto m₁ m₂ s hm₁ hm₂,
    unequal_bubble_disc_limit_continuous m₁ m₂ hm₁ hm₂⟩

theorem scalar_bubble_unequal_mass_cut_density_positive
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    0 < unequalCutDensity m₁ m₂ (Real.sqrt s) := by
  have hsp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hK := unequal_bubble_kallen_pos m₁ m₂ s hm₁ hm₂ hs
  unfold unequalCutDensity
  rw [Real.sq_sqrt hsp.le]
  positivity

theorem scalar_bubble_unequal_mass_above_threshold_nonzero
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  unfold unequalBubbleDiscLimit
  rw [if_neg (not_le.mpr hs)]
  have hK := unequal_bubble_kallen_pos m₁ m₂ s hm₁ hm₂ hs
  have hspos : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hcoef : 0 < 2 * Real.pi * Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s := by
    positivity
  have hne : (-(2 * Real.pi * Real.sqrt
      (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s) : ℝ) ≠ 0 :=
    ne_of_lt (neg_lt_zero.mpr hcoef)
  exact mul_ne_zero (ofReal_ne_zero.mpr hne) Complex.I_ne_zero

theorem scalar_bubble_equal_mass_unequal_route_agreement
    (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s) :
    unequalBubbleDiscLimit m m s =
      ((-(2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s)) : ℝ) : ℂ) * Complex.I := by
  exact unequal_bubble_equal_mass m s hm hs

/-! The unequal-mass Feynman-parameter boundary value and the two-body
phase-space route have the same closed-form coefficient above threshold. -/
theorem scalar_bubble_unequal_mass_disc_eq_cut_density
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    unequalBubbleDiscLimit m₁ m₂ s =
      (-4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ) := by
  exact tendsto_nhds_unique
    (unequal_bubble_disc_tendsto m₁ m₂ s hm₁ hm₂)
    (unequal_bubble_cutkosky m₁ m₂ s hm₁ hm₂ hs)

theorem scalar_bubble_unequal_mass_disc_re_zero
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).re = 0 := by
  rw [scalar_bubble_unequal_mass_disc_eq_cut_density m₁ m₂ s hm₁ hm₂ hs]
  simp [Complex.mul_re]

theorem scalar_bubble_unequal_mass_disc_im_negative
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).im < 0 := by
  rw [scalar_bubble_unequal_mass_disc_eq_cut_density m₁ m₂ s hm₁ hm₂ hs]
  have hρ := scalar_bubble_unequal_mass_cut_density_positive m₁ m₂ s hm₁ hm₂ hs
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, one_mul]
  norm_num at *
  linarith

theorem scalar_bubble_unequal_mass_disc_pure_negative_imaginary
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).re = 0 ∧
      (unequalBubbleDiscLimit m₁ m₂ s).im < 0 := by
  exact ⟨scalar_bubble_unequal_mass_disc_re_zero m₁ m₂ s hm₁ hm₂ hs,
    scalar_bubble_unequal_mass_disc_im_negative m₁ m₂ s hm₁ hm₂ hs⟩

/-! Parent-level unequal-mass cutting statement: above the two-particle
threshold the boundary-value discontinuity converges to the Cutkosky density
and that coefficient is genuinely nonzero.  This is the finite-dimensional
one-loop assembly corresponding to the human cutting-rule route cited above. -/
theorem scalar_bubble_unequal_mass_cut_nontrivial
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (-(4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) ∧
      unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  have hcut := unequal_bubble_cutkosky m₁ m₂ s hm₁ hm₂ hs
  have hne := scalar_bubble_unequal_mass_above_threshold_nonzero m₁ m₂ s hm₁ hm₂ hs
  refine ⟨?_, hne⟩
  exact hcut

/-! The Cutkosky limit and its sign information form one physical
signature: above threshold the discontinuity is a nonzero, purely negative
imaginary multiple of the positive phase-space density. -/
theorem scalar_bubble_unequal_mass_cut_physical_signature
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (-(4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) ∧
      (unequalBubbleDiscLimit m₁ m₂ s).re = 0 ∧
      (unequalBubbleDiscLimit m₁ m₂ s).im < 0 ∧
      unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  have hcut := scalar_bubble_unequal_mass_cut_nontrivial m₁ m₂ s hm₁ hm₂ hs
  have hsign := scalar_bubble_unequal_mass_disc_pure_negative_imaginary
    m₁ m₂ s hm₁ hm₂ hs
  exact ⟨hcut.1, hsign.1, hsign.2, hcut.2⟩

/-! The complementary branch of the normal-threshold assembly. -/
theorem scalar_bubble_unequal_mass_cut_vanishes_at_or_below_threshold
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit m₁ m₂ s = 0 := by
  exact ⟨unequal_bubble_disc_below m₁ m₂ s hm₁ hm₂ hs,
    by simp [unequalBubbleDiscLimit, hs]⟩

end Coelestis.QuantumFieldTheory
