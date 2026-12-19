import Coelestis.Nonequilibrium.CramerCompactTruncation

open MeasureTheory ProbabilityTheory Coelestis.Nonequilibrium

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ω)) (μ.restrict {ω | |ω| ≤ (3 : ℕ)}) :=
  cramer_window_integrable μ id measurable_id 3 t

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    mgf (fun _ => x) μ 0 = 1 := by simp [mgf]
