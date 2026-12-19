import Coelestis.Nonequilibrium.CramerOpenSet

open Coelestis.Nonequilibrium MeasureTheory ProbabilityTheory Set Filter

-- A degenerate law is included. Its transform vanishes at its atom.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (x t : ℝ) :
    t*x - cgf (fun _ => x) μ t = 0 := by
  rw [cgf, mgf_const, Real.log_exp, sub_self]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (same : ∀ i, IdentDistrib (X i) (fun _ => (0 : ℝ)) μ μ) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ) * 1) ≤
      μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ Ioo (-1) 1} := by
  refine cramer_open_set_lower μ X hx hi (fun _ => 0) measurable_const same _
    isOpen_Ioo 0 (by norm_num) 1 ?_
  intro t _
  simp [cgf, mgf_const]
