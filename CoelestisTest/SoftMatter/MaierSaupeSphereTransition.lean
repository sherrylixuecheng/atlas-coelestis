import CoelestisStatements.SoftMatter.MaierSaupeSphereTransition

/-! A transverse coordinate director gives a hemisphere of mass 1/2, and
the actual sphere has a positive ordered equilibrium at coexistence. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Coelestis.SoftMatter

private noncomputable def transverseDirector : MaierSaupeSphere :=
  ⟨EuclideanSpace.single 1 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

example : maierSaupeSphereLaw
    (maierSaupeSphereCosine transverseDirector ⁻¹' Ioc (0 : ℝ) 1) = (2 : ℝ≥0∞)⁻¹ := by
  have hCos : Measurable (maierSaupeSphereCosine transverseDirector) :=
    (continuous_const.inner continuous_subtypeVal).measurable
  rw [← Measure.map_apply hCos measurableSet_Ioc, maierSaupe_sphere_cosine_uniform,
    maierSaupeAngularMeasure, smul_apply, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left (by norm_num : (-1 : ℝ) ≤ 0)), Real.volume_Ioc]
  norm_num

example : ∃ b δ : ℝ, 1 / 10 < b ∧ 0 < δ ∧
    IsMaierSaupeOrientationMinimizer maierSaupeSphereLaw (maierSaupeSphereCosine transverseDirector)
      b (fun _ => 1) ∧
    (∃ f, IsMaierSaupeOrientationMinimizer maierSaupeSphereLaw (maierSaupeSphereCosine transverseDirector) b f ∧
      maierSaupeOrientationMoment maierSaupeSphereLaw (maierSaupeSphereCosine transverseDirector) f = δ) := by
  obtain ⟨b, _, δ, hb, _, hd, _, _, hIso, hOrd, hM, _, _, _⟩ :=
    maierSaupe_sphere_first_order_transition transverseDirector
  exact ⟨b, δ, hb, hd, hIso, _, hOrd, hM⟩

end Coelestis.SoftMatter
