import Coelestis.AdvancedQuantum.CookForwardExistence

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum.CookForwardExistenceTest

open Coelestis.AdvancedQuantum

/-- Non-constant comparison dynamics on `ℂ`: multiplication by the phase `exp(i/t)`.
The forward velocity has norm `‖x‖/t²`, integrable on `(1, ∞)`. -/
private noncomputable def phaseIso (t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv := LinearEquiv.smulOfUnit
    (Units.mk0 (Complex.exp ((1 / t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))
  norm_map' x := by
    change ‖Complex.exp ((1 / t : ℝ) * Complex.I) • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem phaseIso_apply (t : ℝ) (x : ℂ) :
    phaseIso t x = Complex.exp ((1 / t : ℝ) * Complex.I) * x := rfl

private theorem phaseIso_symm_apply (t : ℝ) (y : ℂ) :
    (phaseIso t).symm y = Complex.exp (-((1 / t : ℝ) * Complex.I)) * y := by
  change ((Units.mk0 (Complex.exp ((1 / t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))⁻¹ :
    ℂˣ) • y = _
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, Complex.exp_neg]

private theorem phaseIso_tendsto (x : ℂ) :
    Tendsto (fun t => phaseIso t x) atTop (𝓝 x) := by
  have hinv : Tendsto (fun t : ℝ => ((1 / t : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at h
    refine h.congr fun t => ?_
    simp [one_div]
  have h0 : Tendsto (fun t : ℝ => ((1 / t : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (0 * Complex.I)) := hinv.mul_const _
  have h1 := ((Complex.continuous_exp.tendsto _).comp h0).mul_const x
  simp only [zero_mul, Complex.exp_zero, one_mul] at h1
  exact h1

/-- Integrable majorant `c / t²` for a phase times a fixed vector. -/
private theorem integrableOn_phase_velocity (c : ℂ) (sign : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (((sign * (1 / t) : ℝ) : ℂ) * Complex.I) *
      ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) * c) (Ioi 1) := by
  have hBound : IntegrableOn (fun t : ℝ => ‖c‖ * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  refine hBound.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : (t : ℝ) ≠ 0 := (lt_trans one_pos ht).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp [ht0])
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real,
      Complex.norm_I, Real.norm_of_nonneg (by positivity), Real.rpow_neg ht0.le,
      Real.rpow_two]
    apply le_of_eq
    ring

private theorem phaseIso_forward_cook (x : ℂ) :
    ∃ velocity : ℝ → ℂ, IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => phaseIso s x) (velocity t) t := by
  refine ⟨fun t => -(Complex.exp (((1 / t : ℝ) : ℂ) * Complex.I) *
      ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) * x), ?_, ?_⟩
  · refine (integrableOn_phase_velocity x 1).neg.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [one_mul, Pi.neg_apply]
  intro t ht
  have ht0 : t ≠ 0 := (lt_trans one_pos ht).ne'
  simp only [phaseIso_apply]
  have hinv : HasDerivAt (fun s : ℝ => ((1 / s : ℝ) : ℂ)) (((-(t ^ 2)⁻¹ : ℝ)) : ℂ) t := by
    have := (hasDerivAt_inv ht0).ofReal_comp
    simpa [one_div] using this
  have hexp := (hinv.mul_const Complex.I).cexp.mul_const x
  convert hexp using 1
  push_cast
  ring

private theorem phaseIso_reverse_cook (y : ℂ) :
    ∃ velocity : ℝ → ℂ, IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => (phaseIso s).symm y) (velocity t) t := by
  refine ⟨fun t => Complex.exp (-(((1 / t : ℝ) : ℂ) * Complex.I)) *
      ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) * y, ?_, ?_⟩
  · refine (integrableOn_phase_velocity y (-1)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    push_cast
    ring_nf
  intro t ht
  have ht0 : t ≠ 0 := (lt_trans one_pos ht).ne'
  simp only [phaseIso_symm_apply]
  have hinv : HasDerivAt (fun s : ℝ => ((1 / s : ℝ) : ℂ)) (((-(t ^ 2)⁻¹ : ℝ)) : ℂ) t := by
    have := (hasDerivAt_inv ht0).ofReal_comp
    simpa [one_div] using this
  have hexp := ((hinv.mul_const Complex.I).neg).cexp.mul_const y
  convert hexp using 1
  simp only [Pi.neg_apply]
  push_cast
  ring

/-- Hypothesis witness and known answer for Cook's existence theorem: the forward Cook
condition holds on all of `ℂ` for the phase dynamics, and the resulting wave operator is
the identity (the phase `exp(i/t)` tends to `1`). -/
example : ∃ W : ℂ →ₗᵢ[ℂ] ℂ, (∀ x, Tendsto (fun t => phaseIso t x) atTop (𝓝 (W x))) ∧
    ∀ x, W x = x := by
  obtain ⟨W, hW⟩ := cook_waveOperator_exists phaseIso (D₀ := Set.univ) dense_univ
    fun x _ => phaseIso_forward_cook x
  exact ⟨W, hW, fun x => tendsto_nhds_unique (hW x) (phaseIso_tendsto x)⟩

/-- Density step on its own: convergence on a dense set (here all of `ℂ`) extends to
every complex number, with the expected limit. -/
example (x : ℂ) : ∃ w, Tendsto (fun t => phaseIso t x) atTop (𝓝 w) :=
  comparison_tendsto_of_dense phaseIso (D₀ := Set.univ) dense_univ
    (fun d _ => ⟨d, phaseIso_tendsto d⟩) x

/-- Hypothesis witness for the two-sided theorem: forward and reverse Cook conditions hold
together for the phase dynamics, with sector `S = ℂ`. -/
example : ∃ W : ℂ →ₗᵢ[ℂ] ℂ, (∀ x, Tendsto (fun t => phaseIso t x) atTop (𝓝 (W x))) ∧
    Set.range W = Set.univ :=
  cook_asymptotic_complete_of_integrable_velocities phaseIso (D₀ := Set.univ) dense_univ
    (fun x _ => phaseIso_forward_cook x) (D := Set.univ) (fun _ _ _ => Set.mem_univ _)
    (by simp) (fun y _ => phaseIso_reverse_cook y)

end Coelestis.AdvancedQuantum.CookForwardExistenceTest
