import Coelestis.CriticalPhenomena.FSSZeroModeSumRule

open MeasureTheory Coelestis.CriticalPhenomena
open scoped InnerProductSpace

example {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : OrthonormalBasis ι ℝ E) (j : ι) :
    (0 : ℝ) ≤ ∫ ω : Ω, ‖⟪b j, (0 : E)⟫_ℝ‖ ^ 2 ∂μ := by
  classical
  simpa using fss_zero_mode_from_ir_bounds (μ := μ)
    b j (fun _ => 0) 0 0 (fun _ => 1)
    (by simp) (by simp) (by simp)
