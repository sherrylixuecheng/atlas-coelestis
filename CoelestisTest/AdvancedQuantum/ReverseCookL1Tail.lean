import Coelestis.AdvancedQuantum.ReverseCookL1Tail

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

example :
    Set.range (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry = (Set.univ : Set ℂ) := by
  refine reverseCook_complete_of_integrable_velocity
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry
    (fun _ => tendsto_const_nhds) (Set.subset_univ _) (D := Set.univ) (by simp) ?_
  intro y hy
  exact ⟨fun _ => 0, integrable_zero _ _ _, fun t _ => hasDerivAt_const t y⟩

end Coelestis.AdvancedQuantum

open Coelestis.AdvancedQuantum

/-- Non-constant comparison dynamics: multiplication by the phase exp(i/t), which tends to the
identity; the reverse orbit has velocity of norm ‖y‖/t², integrable on (1, ∞). -/
private noncomputable def phaseIso (t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv := LinearEquiv.smulOfUnit
    (Units.mk0 (Complex.exp ((1 / t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))
  norm_map' x := by
    change ‖Complex.exp ((1 / t : ℝ) * Complex.I) • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem phaseIso_symm_apply (t : ℝ) (y : ℂ) :
    (phaseIso t).symm y = Complex.exp (-((1 / t : ℝ) * Complex.I)) * y := by
  change ((Units.mk0 (Complex.exp ((1 / t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))⁻¹ : ℂˣ) • y = _
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, Complex.exp_neg]

private theorem norm_phase (t : ℝ) : ‖Complex.exp (-(((1 / t : ℝ) : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- Hypothesis witness for the phase dynamics above: the strong limit and the
integrable-velocity hypotheses all hold. In `ℂ` every linear isometry is onto, so the
conclusion is automatic; the content of this example is that the hypotheses are met. -/
example : Set.range (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) = (Set.univ : Set ℂ) := by
  refine reverseCook_complete_of_integrable_velocity phaseIso LinearIsometry.id ?_
    (Set.subset_univ _) (D := Set.univ) (by simp) ?_
  · intro x
    have hinv : Tendsto (fun t : ℝ => ((1 / t : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h
      refine h.congr fun t => ?_
      simp [one_div]
    have h0 : Tendsto (fun t : ℝ => ((1 / t : ℝ) : ℂ) * Complex.I) atTop (𝓝 (0 * Complex.I)) :=
      hinv.mul_const _
    have h1 := ((Complex.continuous_exp.tendsto _).comp h0).mul_const x
    simp only [zero_mul, Complex.exp_zero, one_mul] at h1
    exact h1
  · intro y _
    refine ⟨fun t => Complex.exp (-(((1 / t : ℝ) : ℂ) * Complex.I)) *
      ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) * y, ?_, ?_⟩
    · have hBound : IntegrableOn (fun t : ℝ => ‖y‖ * t ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
      refine hBound.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        have ht0 : (t : ℝ) ≠ 0 := (lt_trans one_pos ht).ne'
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := simp [ht0])
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 < t := lt_trans one_pos ht
        rw [norm_mul, norm_mul, norm_phase, norm_mul, Complex.norm_real, Complex.norm_I,
          Real.norm_of_nonneg (by positivity), Real.rpow_neg ht0.le, Real.rpow_two]
        apply le_of_eq
        ring
    · intro t ht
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
