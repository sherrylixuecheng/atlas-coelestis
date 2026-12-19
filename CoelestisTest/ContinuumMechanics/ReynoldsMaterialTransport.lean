import Coelestis.ContinuumMechanics.ReynoldsMaterialTransport

/-!
# FL-25 tests

Consider a stationary region of finite measure with scalar density equal to
time. The material rate is one, so the derivative of the total is the measure
of the region. This applies, for example, to Lebesgue measure restricted to a
bounded measurable set.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

open MeasureTheory Filter
open scoped Topology

example (μ : Measure ℝ) [IsFiniteMeasure μ] (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ _x : ℝ, t ∂μ) (μ.real Set.univ) t₀ := by
  let q : ℝ × ℝ → ℝ := Prod.fst
  let Dq : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ
  let X : ℝ → ℝ → ℝ := fun _ a => a
  let J : ℝ → ℝ → ℝ := fun _ _ => 1
  let v : ℝ → ℝ → ℝ := fun _ _ => 0
  have hr (t x : ℝ) : reynoldsMaterialRate q Dq v v t x = 1 := by
    simp [reynoldsMaterialRate, q, Dq, v]
  have h := reynolds_material_transport μ (fun _ => μ) X J q Dq v v (fun _ => 1)
    t₀ Set.univ Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [q, hr, integral_const] using h
  · exact Filter.Eventually.of_forall (fun _ => by simp [q, X, J])
  · simp [hr, J]
  · exact Filter.Eventually.of_forall (fun a t _ => hasDerivAt_const t a)
  · exact Filter.Eventually.of_forall (fun a _ _ =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  · exact Filter.Eventually.of_forall (fun _ t _ => by simpa [J, v] using hasDerivAt_const t (1 : ℝ))
  · exact Filter.Eventually.of_forall (fun _ => by simp [q, J, aestronglyMeasurable_const])
  · simp [q, J]
  · simp [hr, J, aestronglyMeasurable_const]
  · exact Filter.Eventually.of_forall (fun _ _ _ => by norm_num [hr, J])
  · simp

end Coelestis.ContinuumMechanics.Test
