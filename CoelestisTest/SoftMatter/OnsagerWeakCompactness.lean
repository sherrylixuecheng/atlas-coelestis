import Coelestis.SoftMatter.OnsagerWeakCompactness

/-! A finite orientation model checks a known gain and a nonempty weak sublevel. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

private noncomputable def firstAxis : ProbabilityMeasure Bool :=
  ⟨Measure.dirac false, inferInstance⟩

private noncomputable def secondAxis : ProbabilityMeasure Bool :=
  ⟨Measure.dirac true, inferInstance⟩

private def axisPenalty : C(Bool × Bool, ℝ) :=
  ⟨fun z => if z = (false, false) then 1 else 0, continuous_of_discreteTopology⟩

example : onsagerWeakPairGain firstAxis axisPenalty secondAxis = 1 := by
  change (∫ z, axisPenalty z ∂(Measure.dirac false).prod (Measure.dirac false)) -
    (∫ z, axisPenalty z ∂(Measure.dirac true).prod (Measure.dirac true)) = 1
  simp [Measure.dirac_prod_dirac, axisPenalty]

example : onsagerWeakPairGain firstAxis axisPenalty firstAxis = 0 := by
  simp [onsagerWeakPairGain]

example : {ν | (0 : ℝ) ≤ onsagerWeakPairGain firstAxis axisPenalty ν ∧
    ∀ φ : C(Bool, ℝ), onsagerWeakEntropyTest firstAxis ν φ ≤
      0 * onsagerWeakPairGain firstAxis axisPenalty ν}.Nonempty := by
  refine ⟨firstAxis, le_of_eq (sub_self _).symm, fun φ => ?_⟩
  have h := Real.add_one_le_exp (φ false)
  change (∫ x, φ x ∂Measure.dirac false) -
    (∫ x, (Real.exp (φ x) - 1) ∂Measure.dirac false) ≤ 0 * _
  rw [integral_dirac, integral_dirac, zero_mul]
  linarith only [h]

end Coelestis.SoftMatter
