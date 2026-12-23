import Coelestis.Nonequilibrium.BrownianDriftDiffusion

/-! Tests for NE-32 (Gaussian drift-diffusion increment law from pre-Brownian motion).

Gap: Mathlib at the pinned revision has no construction of a pre-Brownian process, so the
hypothesis `IsPreBrownianReal B P` stays abstract. Drift, diffusion constant and times are
concrete in every application. -/

open Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Known answer: the elapsed duration between times 1 and 3 is 2. -/
example : nnDist ((3 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) = 2 := by
  ext
  rw [coe_nndist, Real.dist_eq]
  norm_num

/-- Drift `v = 3`, diffusion constant `D = 1/2`, times `s = 1`, `t = 3`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :=
  brownian_drift_diffusion_law hB 3 (1 / 2) 1 3

/-- The same law for the reflected process `-B`, which Mathlib shows is again pre-Brownian. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :=
  brownian_drift_diffusion_law hB.neg (-1) 2 0 5

/-- Known answer: with `D = 0` the transition is deterministic; drift `v = 2` from `s = 0`
to `t = 1` gives the Dirac law at 2. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    HasLaw (fun _ : Ω => (2 : ℝ)) (Measure.dirac 2) P := by
  simpa [gaussianReal_zero_var] using brownian_drift_diffusion_law hB 2 0 0 1
