import Coelestis.SoftMatter.TubeMidpointResetDiffusion

/-! A midpoint at site 3 between endpoints 0 and 6 with fair 0/2 holding times
has mean exit 9. Independent symmetric unit steps give diffusivity 1/18. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private noncomputable def half : unitInterval := Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)

private noncomputable def holds : Measure ℝ≥0∞ := bernoulliMeasure 2 0 half

private noncomputable def increments : Measure ℝ := bernoulliMeasure 1 (-1) half

private instance : IsProbabilityMeasure holds := by unfold holds; infer_instance
private instance : IsProbabilityMeasure increments := by unfold increments; infer_instance

private theorem holding_mean : (∫⁻ s, s ∂holds) = 1 := by
  have hFinite : ∀ᵐ t ∂holds, t < ∞ := by
    unfold holds
    rw [bernoulliMeasure_def, ae_add_measure_iff]
    have hMeas : MeasurableSet {t : ℝ≥0∞ | t < ∞} :=
      measurableSet_lt measurable_id measurable_const
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hMeas).2 (by norm_num)) _,
      Measure.ae_smul_measure ((ae_dirac_iff hMeas).2 (by norm_num)) _⟩
  have hReal : (∫ s, s.toReal ∂holds) = 1 := by
    unfold holds
    rw [integral_bernoulliMeasure]
    norm_num [half, Set.projIcc, smul_eq_mul]
  have hInt : Integrable ENNReal.toReal holds := by
    unfold holds
    exact integrable_bernoulliMeasure _ _ _ _
  calc
    _ = ∫⁻ s, ENNReal.ofReal s.toReal ∂holds :=
      lintegral_congr_ae (hFinite.mono fun _ hs => (ENNReal.ofReal_toReal hs.ne).symm)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => ENNReal.toReal_nonneg),
        hReal, ENNReal.ofReal_one]

private theorem increment_lp : MemLp (id : ℝ → ℝ) 2 increments := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
  exact integrable_bernoulliMeasure _ _ _ _

private theorem increment_mean : (∫ x, x ∂increments) = 0 := by
  unfold increments
  rw [integral_bernoulliMeasure]
  norm_num [half, Set.projIcc, smul_eq_mul]

private theorem increment_var : (∫ x, x ^ 2 ∂increments) = 1 := by
  unfold increments
  rw [integral_bernoulliMeasure]
  norm_num [half, Set.projIcc, smul_eq_mul]

example :
    (∫ runs, tubeMidpointResetWait 3 0 runs ∂tubeResetMeasure holds) = 9 ∧
      ∃ P : ℝ → (ℕ → TubeResetState) → ℕ, (∀ t, Measurable (P t)) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (fun state => tubeResetDisplacement P t state ^ 2)
          ((tubeResetMeasure holds).prod (tubeResetStepMeasure increments))) ∧
        Tendsto (fun t : ℝ => (∫ runs, (P t runs : ℝ) ∂tubeResetMeasure holds) / t) atTop
          (𝓝 (1 / 9)) ∧
        Tendsto (fun t : ℝ =>
          (∫ state, tubeResetDisplacement P t state ^ 2
            ∂((tubeResetMeasure holds).prod (tubeResetStepMeasure increments))) / (2 * t))
          atTop (𝓝 (1 / 18)) := by
  obtain ⟨hTime, P, hP, _, hInt, hRate, hDiff⟩ := tube_midpoint_reset_diffusion holds increments
    3 (by decide) 1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by rw [holding_mean]; simp) (by rw [holding_mean]; norm_num)
    increment_lp increment_mean (by rw [increment_var]; norm_num)
  refine ⟨?_, P, hP, hInt, ?_, ?_⟩
  · norm_num at hTime ⊢
    exact hTime
  · norm_num at hRate ⊢
    exact hRate
  · norm_num at hDiff ⊢
    exact hDiff

end CoelestisTest.SoftMatter
