import Coelestis.SoftMatter.TubeNetDiffusivity

/-! PS-11 · A known answer for the coordinate mean-square displacement at zero count. -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.SoftMatter

example {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (X : ℕ → Ξ → ℝ) (t : ℝ) :
    tubeNetMSD μ ν (fun _ _ => 0) X t = 0 := by
  simp [tubeNetMSD]

example {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) : tubeNetMSD μ ν (fun _ _ => 1) (fun _ _ => 2) t = 4 := by
  norm_num [tubeNetMSD, integral_const]

end Coelestis.SoftMatter
