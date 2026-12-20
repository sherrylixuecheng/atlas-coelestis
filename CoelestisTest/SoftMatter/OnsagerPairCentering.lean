import Coelestis.SoftMatter.OnsagerPairCentering

/-!
# Tests for the PS-13 reference pair energy
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.SoftMatter

example : ∃ (μ : Measure Unit), IsProbabilityMeasure μ ∧
    AEStronglyMeasurable (fun _ : Unit × Unit => (4 : ℝ)) (μ.prod μ) ∧
    (∀ z : Unit × Unit, |(fun _ : Unit × Unit => (4 : ℝ)) z| ≤ 4) ∧
    (∀ x y : Unit, (fun _ : Unit × Unit => (4 : ℝ)) (x, y) =
      (fun _ : Unit × Unit => (4 : ℝ)) (y, x)) ∧
    (∀ _x : Unit, (∫ _y : Unit, (4 : ℝ) ∂μ) = 4) ∧
    Integrable (fun _ : Unit => (1 : ℝ)) μ ∧
    (∫ _x : Unit, (1 : ℝ) ∂μ) = 1 := by
  let μ : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  refine ⟨μ, inferInstance, aestronglyMeasurable_const, by norm_num, fun _ _ => rfl,
    fun _ => by simp, integrable_const 1, by simp⟩

example : (∫ _z : Unit × Unit, (4 : ℝ) ∂((Measure.dirac ()).prod (Measure.dirac ()))) =
    4 := by
  simp

end Coelestis.SoftMatter
