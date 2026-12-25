import Coelestis.ChemicalEngineering.GraetzSeriesPDE

open Coelestis.ChemicalEngineering Set

/-- Uniform bound of a regular profile and its slope, by compactness. -/
private theorem graetzMode_bound' (q : ℝ) : ∃ C : ℝ,
    (∀ r ∈ Icc (0 : ℝ) 1, |graetzMode q r| ≤ C) ∧
      ∀ r ∈ Ioo (0 : ℝ) 2, |graetzModeSlope q r| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (graetzMode_continuous q).continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (graetzModeSlope_continuous q).continuousOn
  exact ⟨max C₁ C₂, fun r hr => le_max_of_le_left (hC₁ r hr),
    fun r hr => le_max_of_le_right (hC₂ r (Ioo_subset_Icc_self hr))⟩

-- Known answer: the single-mode series for the first eigenvalue vanishes on the wall.
example : ∃ q : ℝ, ∀ z : ℝ,
    graetzSeriesTemperature (ι := Unit) (fun _ => q) (fun _ => 1) 1 z = 0 := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  exact ⟨q, graetz_series_wall _ _ (fun _ => hWall)⟩

-- Non-vacuity: all hypotheses hold together for the uniform inlet profile with the first mode
-- alone, so the series satisfies the Graetz equation at `r = 1/2`, `z = 1`.
example : ∃ q : ℝ, HasDerivAt
    (fun r' => r' * deriv (fun s => graetzSeriesTemperature (ι := Unit) (fun _ => q)
      (fun _ => 1) s 1) r')
    (graetzRadialWeight (1 / 2) * deriv (fun z' => graetzSeriesTemperature (ι := Unit)
      (fun _ => q) (fun _ => 1) (1 / 2) z') 1) (1 / 2) := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  obtain ⟨C, hC, hCs⟩ := graetzMode_bound' q
  exact ⟨q, (graetz_series_solves_pde (ι := Unit) (fun _ => q) (fun _ => C) (fun _ => 1)
    (fun _ => hWall) (fun _ r hr => hC r hr) (fun _ r hr => hCs r ⟨hr.1, hr.2.trans one_lt_two⟩)
    (fun _ _ => Summable.of_finite) 1 (1 / 2) one_pos ⟨by norm_num, by norm_num⟩).2⟩
