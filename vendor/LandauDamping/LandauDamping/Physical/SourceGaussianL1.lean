import LandauDamping.Physical.SourceGaussianCutoff
import LandauDamping.Book.Independent.MassCorrection
import LandauDamping.Limit.DatumBridge.PhysicalClass

/-!
# L1 and total-mass convergence of the source Gaussian cutoff

At positive width the Gaussian multiplier has norm at most one and tends pointwise to one as its
width tends to zero. Dominated convergence therefore gives both physical `L¹` convergence and
convergence of the iterated source total-mass integral.
-/

namespace LandauDamping.IndepMV

open Filter Geometry MeasureTheory
open scoped Topology

noncomputable section

variable {d : ℕ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The positive-width Gaussian cutoff converges to the source in physical `L¹`. -/
theorem tendsto_integral_norm_sourceGaussianCutoff_sub
    (hu : Integrable (Function.uncurry u) (Limit.physProdMeasure d)) :
    Tendsto (fun tau : ℝ =>
      ∫ p : X d × EuclideanSpace ℝ (Fin d),
        ‖sourceGaussianCutoff tau u (fun i => p.1 i) p.2 - u (fun i => p.1 i) p.2‖
          ∂(Limit.physProdMeasure d))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (F := fun (tau : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) =>
      ‖sourceGaussianCutoff tau u (fun i => p.1 i) p.2 - u (fun i => p.1 i) p.2‖)
    (f := fun _ => (0 : ℝ))
    (μ := Limit.physProdMeasure d)
    (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (fun p : X d × EuclideanSpace ℝ (Fin d) => 2 * ‖u (fun i => p.1 i) p.2‖)
    (by
      filter_upwards with tau
      have hc : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ((Real.exp (-tau * ‖p.2‖ ^ 2) : ℝ) : ℂ)) := by fun_prop
      exact ((hc.aestronglyMeasurable.mul hu.aestronglyMeasurable).sub
        hu.aestronglyMeasurable).norm)
    (by
      filter_upwards [self_mem_nhdsWithin] with tau htau
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hcut := norm_sourceGaussianCutoff_le (u := u) tau htau.le
          (fun i => p.1 i) p.2
        calc
          ‖sourceGaussianCutoff tau u (fun i => p.1 i) p.2 - u (fun i => p.1 i) p.2‖
              ≤ ‖sourceGaussianCutoff tau u (fun i => p.1 i) p.2‖ +
                  ‖u (fun i => p.1 i) p.2‖ := norm_sub_le _ _
          _ ≤ 2 * ‖u (fun i => p.1 i) p.2‖ := by linarith)
    (hu.norm.const_mul 2)
    (Filter.Eventually.of_forall fun p => by
      have h : Tendsto (fun tau : ℝ =>
          sourceGaussianCutoff tau u (fun i => p.1 i) p.2 - u (fun i => p.1 i) p.2)
          (𝓝 0) (𝓝 0) := by
        simpa using
          ((tendsto_sourceGaussianCutoff_zero (u := u) (fun i => p.1 i) p.2).sub
            (tendsto_const_nhds (x := u (fun i => p.1 i) p.2)))
      simpa using h.norm.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0))
  simpa using hdc

/-- The iterated source total mass of the cutoff converges to the original total mass. -/
theorem tendsto_sourceTotalMass_sourceGaussianCutoff
    (hu : SourceMassIntegrable u) :
    Tendsto (fun tau : ℝ => sourceTotalMass (sourceGaussianCutoff tau u))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (sourceTotalMass u)) := by
  unfold sourceTotalMass
  have hinter : ∀ tau v,
      (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi),
        sourceGaussianCutoff tau u x v) =
      ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ) *
        ∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v := by
    intro tau v
    simp only [sourceGaussianCutoff]
    change (∫ x in _, ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ) • u x v) = _
    rw [integral_smul]
    rfl
  simp_rw [hinter]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v‖)
  · filter_upwards with tau
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) =>
        ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with tau htau
    exact Filter.Eventually.of_forall fun v => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      nth_rewrite 2 [← one_mul ‖∫ x in _, u x v‖]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htau.le) (sq_nonneg ‖v‖)))
        (norm_nonneg _)
  · exact hu.2.norm
  · exact Filter.Eventually.of_forall fun v => by
      have hgauss : Tendsto
          (fun tau : ℝ => ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 1) := by
        have h : ContinuousAt
            (fun tau : ℝ => ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ)) 0 := by fun_prop
        simpa using h.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
      simpa using (hgauss.mul_const
        (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v))

end

end LandauDamping.IndepMV
