import Coelestis.QuantumFieldTheory.UnruhMellinBoundary
import Coelestis.QuantumFieldTheory.UnruhOccupation

/-!
# QF-24 · Abel limits of the complex-damped Rindler Mellin integrals

The integral is holomorphic in the damping parameter on the right half-plane.
A local real exponential majorant justifies differentiation. The identity
theorem extends the real-damping evaluation to that half-plane. Approaching
the two imaginary damping directions now gives actual Abel limits of
oscillatory integrals. Their ratio and canonical normalization give the
Planck law. Identification of the integrals as full field-mode overlaps is
a separate input.
-/

set_option autoImplicit false
open Complex MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Mellin integral with a complex damping parameter. -/
noncomputable def unruhDampedMellin (σ ω : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((σ : ℂ) + (ω : ℂ) * I - 1) *
    Complex.exp (-z * (t : ℂ))

/-- Right-half-plane evaluation of the actual complex-damped integral. -/
theorem unruh_mellin_complex_damping (σ ω : ℝ) (hσ : 0 < σ) (z : ℂ) (hz : 0 < z.re) :
    unruhDampedMellin σ ω z = unruhMellinCoefficient σ ω z := by
  let U := {w : ℂ | 0 < w.re}
  let s : ℂ := (σ : ℂ) + (ω : ℂ) * I
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (w : ℂ) (t : ℝ) := (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ))
  let D (w : ℂ) (t : ℝ) := -(t : ℂ) * F w t
  have hOpen : IsOpen U := by
    change IsOpen (Complex.re ⁻¹' Ioi (0 : ℝ))
    exact continuous_re.isOpen_preimage _ isOpen_Ioi
  have hCont (w : ℂ) : ContinuousOn (F w) (Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul (fun t ht => ?_) (by fun_prop)
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).continuousWithinAt
  have hNorm (w : ℂ) (t : ℝ) (ht : 0 < t) :
      ‖F w t‖ = t ^ (σ - 1) * Real.exp (-w.re * t) := by
    simp [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, s]
  have hIntegrable (w : ℂ) (hw : 0 < w.re) : Integrable (F w) μ := by
    have hi : Integrable (fun t : ℝ => t ^ (σ - 1) * Real.exp (-w.re * t)) μ := by
      simpa only [Real.rpow_one, IntegrableOn, μ] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < σ - 1)
          zero_lt_one hw)
    apply Integrable.mono' hi ((hCont w).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hNorm w t ht).le
  have hDiff : DifferentiableOn ℂ (unruhDampedMellin σ ω) U := by
    intro w hw
    have hwpos : 0 < w.re := hw
    let d := w.re / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hN : {v : ℂ | d < v.re} ∈ 𝓝 w := by
        change Complex.re ⁻¹' Ioi d ∈ 𝓝 w
        exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (show d < w.re from by dsimp [d]; linarith)
    have hMajor : Integrable (fun t : ℝ => t ^ σ * Real.exp (-d * t)) μ := by
      simpa only [Real.rpow_one, IntegrableOn, μ] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < σ)
          zero_lt_one hd)
    have hMeasD : AEStronglyMeasurable (D w) μ :=
      (((by fun_prop : Continuous (fun t : ℝ => -(t : ℂ))).continuousOn.mul
        (hCont w)).aestronglyMeasurable measurableSet_Ioi)
    have hBound : ∀ᵐ t ∂μ, ∀ v ∈ {v : ℂ | d < v.re},
        ‖D v t‖ ≤ t ^ σ * Real.exp (-d * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro v hv
      have htpos : 0 < t := ht
      simp only [D, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos htpos, hNorm v t htpos]
      have hp : t * t ^ (σ - 1) = t ^ σ := by
        calc
          _ = t ^ (1 : ℝ) * t ^ (σ - 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add htpos, show 1 + (σ - 1) = σ by ring]
      rw [← mul_assoc, hp]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg htpos.le _)
      have hv' : d < v.re := hv
      exact mul_le_mul_of_nonneg_right (neg_le_neg hv'.le) htpos.le
    have hDeriv : ∀ᵐ t ∂μ, ∀ v ∈ {v : ℂ | d < v.re}, HasDerivAt (fun u => F u t) (D v t) v := by
      exact Eventually.of_forall fun t v _ => by
        apply (((((hasDerivAt_id v).neg).mul_const (t : ℂ)).cexp).const_mul _).congr_deriv
        dsimp [D, F]
        ring
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hN
      (Eventually.of_forall fun v => (hCont v).aestronglyMeasurable measurableSet_Ioi)
      (hIntegrable w hwpos) hMeasD hBound hMajor hDeriv).2
    exact h.differentiableAt.differentiableWithinAt
  have hCoeff : DifferentiableOn ℂ (unruhMellinCoefficient σ ω) U := by
    have he : Set.EqOn (unruhMellinCoefficient σ ω)
        (fun w => Complex.exp (Complex.log w * (-(σ : ℂ) - (ω : ℂ) * I)) *
          Complex.Gamma s) U := by
      intro w hw
      have hnz : w ≠ 0 := by
        intro h
        subst w
        simpa [U] using hw
      simp only [unruhMellinCoefficient, s, Complex.cpow_def_of_ne_zero hnz]
    refine DifferentiableOn.congr ?_ he
    intro w hw
    have hLog := (Complex.hasDerivAt_log (show w ∈ Complex.slitPlane from Or.inl hw))
    exact (((hLog.mul_const _).cexp).mul_const _).differentiableAt.differentiableWithinAt
  have hClose : (1 : ℂ) ∈ closure
      ({w | unruhDampedMellin σ ω w = unruhMellinCoefficient σ ω w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r := 1 + ε / 2
    have hr : 0 < r := by dsimp [r]; positivity
    refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
    · change unruhDampedMellin σ ω r = _
      simpa only [unruhDampedMellin, neg_mul, Complex.ofReal_mul] using
        unruh_mellin_real_damping σ ω r hσ hr
    · simp only [mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      dsimp [r]
      linarith
    · rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hR : 1 - r = - (ε / 2) := by dsimp [r]; ring
      rw [hR, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
      linarith
  exact ((hDiff.analyticOnNhd hOpen).eqOn_of_preconnected_of_mem_closure
    (hCoeff.analyticOnNhd hOpen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num [U]) hClose) hz

/-- The two actual oscillatory integrals have the previously selected Abel
boundary values. -/
theorem unruh_mellin_integral_abel_limits (σ ω : ℝ) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ => unruhDampedMellin σ ω ((ε : ℂ) + I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω I)) ∧
    Tendsto (fun ε : ℝ => unruhDampedMellin σ ω ((ε : ℂ) - I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω (-I))) := by
  constructor
  · refine (unruh_mellin_imaginary_boundary σ ω I (by simp)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (unruh_mellin_complex_damping σ ω hσ _ (by simpa using hε)).symm
  · refine ((unruh_mellin_imaginary_boundary σ ω (-I) (by simp))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa only [sub_eq_add_neg] using
      (unruh_mellin_complex_damping σ ω hσ ((ε : ℂ) - I) (by simpa using hε)).symm

/-- A common canonical normalization of the two Abel coefficients gives the
Planck occupation. The normalization does not change their thermal ratio. -/
theorem unruh_abel_coefficients_planck (σ ω : ℝ) (hω : 0 < ω) (c : ℂ)
    (hn : ‖c * unruhMellinCoefficient σ ω I‖ ^ 2 -
      ‖c * unruhMellinCoefficient σ ω (-I)‖ ^ 2 = 1) :
    ‖c * unruhMellinCoefficient σ ω (-I)‖ ^ 2 =
      1 / (Real.exp (2 * Real.pi * ω) - 1) := by
  have hx : 0 < 2 * Real.pi * ω := by positivity
  have hr : ‖c * unruhMellinCoefficient σ ω (-I)‖ =
      Real.exp (-(2 * Real.pi * ω) / 2) * ‖c * unruhMellinCoefficient σ ω I‖ := by
    rw [norm_mul, norm_mul, unruh_mellin_boundary_amplitude_ratio,
      show -(2 * Real.pi * ω) / 2 = -Real.pi * ω by ring]
    ring
  exact (unruh_bogoliubov_planck _ _ _ hx hn hr).1

end Coelestis.QuantumFieldTheory
