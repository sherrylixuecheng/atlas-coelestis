import Coelestis.SoftMatter.HelfrichIntegratedParallelAssembly

/-! PS-20 witness on a unit-area patch with unequal curvatures 1 and 2.
Unit bending modulus and tension, with zero spontaneous curvature, give
the integrated derivative 3/2 for every choice of Gaussian modulus. -/

set_option autoImplicit false

open MeasureTheory Coelestis.SoftMatter

example (κG : ℝ) :
    HasDerivAt
      (fun t => ∫ _x, helfrichParallelDensity 1 κG 0 1 1 2 t ∂Measure.dirac ())
      (3 / 2) 0 := by
  have h := helfrich_integrated_parallel_hasDerivAt (Measure.dirac ())
    (fun _ => 1) (fun _ => 2) measurable_const measurable_const 2 (by norm_num)
    (Filter.Eventually.of_forall (fun _ => by norm_num)) 1 κG 0 1
  have hValue : (∫ _x : Unit, (1 + 2) * (1 + (1 : ℝ) / 2 * (0 ^ 2 - (1 - 2) ^ 2)) -
      2 * 1 * 0 * 1 * 2 ∂Measure.dirac ()) = 3 / 2 := by
    simp only [integral_const, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      if_true, ENNReal.toReal_one, one_smul]
    norm_num
  exact hValue ▸ h
