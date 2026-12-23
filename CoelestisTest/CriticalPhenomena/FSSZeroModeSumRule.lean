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

/-- A two-mode spin field `s = 3 + 4i` of fixed squared norm `N = 25` on `ℂ ≅ ℝ²`, with
zero mode `1` (weight `9`) and the non-constant mode `i` (weight `16`) bounded by the
infrared bound `βinv / gap = 16 / 1`. The sum rule gives `25 - 16 = 9 ≤ ⟨|ŝ₀|²⟩`,
which is the exact zero-mode weight. Known answer: that weight is `9`, so the bound is
attained. -/
example :
    (25 : ℝ) - (∑ _i ∈ Finset.univ.erase (0 : Fin 2), (16 : ℝ) / 1) ≤
      ∫ _ : Unit, ‖⟪Complex.orthonormalBasisOneI 0, (3 + 4 * Complex.I : ℂ)⟫_ℝ‖ ^ 2
        ∂Measure.dirac () ∧
    (∫ _ : Unit, ‖⟪Complex.orthonormalBasisOneI 0, (3 + 4 * Complex.I : ℂ)⟫_ℝ‖ ^ 2
      ∂Measure.dirac ()) = 9 := by
  classical
  refine ⟨?_, by simp; norm_num⟩
  refine fss_zero_mode_from_ir_bounds (μ := Measure.dirac ()) Complex.orthonormalBasisOneI 0
    (fun _ => 3 + 4 * Complex.I) 25 16 (fun _ => 1) ?_ (fun _ => Integrable.of_finite) ?_
  · intro _
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp
      norm_num
