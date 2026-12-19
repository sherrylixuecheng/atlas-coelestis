import Coelestis.Nonequilibrium.CramerRestrictedProduct

open MeasureTheory ProbabilityTheory Coelestis.Nonequilibrium

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) : mgf (fun _ : Ω => (0 : ℝ)) μ t = 1 := by simp [mgf]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ) :
    mgf (fun ω => ∑ i : Fin 2, X i ω) (μ.restrict {ω | ∀ i : Fin 2, |X i ω| ≤ (1 : ℕ)}) 0 =
      (mgf Y (μ.restrict {ω | |Y ω| ≤ (1 : ℕ)}) 0) ^ 2 :=
  cramer_restricted_product μ X hx hi Y hy same 1 2 0
