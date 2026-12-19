import Coelestis.Nonequilibrium.BrownianDriftDiffusion

open Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory
open scoped NNReal

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    HasLaw (fun _ : Ω => (2 : ℝ)) (Measure.dirac 2) P := by
  simpa [gaussianReal_zero_var] using brownian_drift_diffusion_law hB 2 0 0 1
