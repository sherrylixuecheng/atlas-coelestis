import Coelestis.ChemicalEngineering.GraetzFlowSeries

open Coelestis.ChemicalEngineering Set Filter Topology SturmLiouville

-- Known answer: for the zero inlet profile the full-spectrum series vanishes identically.
example (r z : ℝ) : graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 0) r z = 0 := by
  simp [graetzSeriesTemperature, graetzProjCoeff]

-- Non-vacuity: the uniform inlet `f = 1` satisfies all three parts of the Graetz problem.
example :
    (∀ z, graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) 1 z = 0) ∧
    (∀ z r, 0 < z → r ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun z' =>
          graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) r z') z ∧
      HasDerivAt
        (fun r' => r' * deriv (fun s =>
          graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) s z) r')
        (graetzRadialWeight r * deriv (fun z' =>
          graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) r z') z) r) ∧
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) r z - 1) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  graetz_problem_solution (fun _ => 1) continuous_const

-- Non-vacuity of the identification for the uniform inlet at `z = 1`.
example : (graetzFlow 1 (graetzInletVec (fun _ => 1) continuous_const) : ℝ → ℝ) =ᵐ[vol01]
    fun r => Real.sqrt (graetzRadialWeight r) *
      graetzSeriesTemperature (fun q : GraetzIndex => q.1) (fun _ => 1) r 1 :=
  graetzFlow_eq_series _ continuous_const one_pos

-- Non-vacuity of the polynomial slope bound: the first mode at `r = 1/2`.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧ |graetzModeSlope q (1 / 2)| ≤ |q| * (2 * |q| *
    Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1) * (1 / 2) := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  exact ⟨q, hWall, graetzModeSlope_abs_le_poly q hWall ⟨by norm_num, by norm_num⟩⟩
