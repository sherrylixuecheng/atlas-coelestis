import Coelestis.ChemicalEngineering.GraetzSeriesNusselt

open Coelestis.ChemicalEngineering Set Filter
open scoped Topology

-- Known answers: axis normalization and regular-axis flux of the series profile.
example : graetzMode 7 0 = 1 := graetzMode_zero 7
example : graetzModeFlux 7 0 = 0 := graetzModeFlux_zero 7

-- At `q = 0` the regular profile is the constant `1`, which is not an eigenfunction.
example (r : ℝ) : graetzMode 0 r = 1 := by
  simp [graetzMode, graetzSeries_q_zero]

-- Every series eigenvalue exceeds 7.313, so `q = 7` is not one.
example : graetzSeries 7 1 ≠ 0 := fun h => by
  have := graetz_series_eigenvalue_gt 7 h
  norm_num at this

-- Non-vacuity of the Sturm comparison: the positive first mode compared with itself.
example : ∃ q R J, IsGraetzPositiveMode q R J ∧ q ≤ q := by
  obtain ⟨q, -, -, hWall, hFirst⟩ := graetz_first_mode_series
  have hM := graetzMode_isPositiveMode q hWall hFirst
  refine ⟨q, graetzMode q, graetzModeFlux q, hM, ?_⟩
  exact graetz_eigenvalue_ge_first q q _ _ (graetzMode q) (graetzModeFlux q) hM
    (graetzMode_continuous q) (graetzModeFlux_continuous q) (graetzModeFlux_zero q)
    (by rw [graetzMode_one]; exact hWall) (by rw [graetzMode_zero]; norm_num)
    (fun r hr => graetzMode_equations q r hr.1.ne')

/-- Uniform bound of a regular profile and its slope on `[0,2]`, by compactness. -/
private theorem graetzMode_bound (q : ℝ) : ∃ C : ℝ,
    (∀ r ∈ Icc (0 : ℝ) 1, |graetzMode q r| ≤ C) ∧
      ∀ r ∈ Ioo (0 : ℝ) 2, |graetzModeSlope q r| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (graetzMode_continuous q).continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (graetzModeSlope_continuous q).continuousOn
  refine ⟨max C₁ C₂, fun r hr => le_max_of_le_left (hC₁ r hr),
    fun r hr => le_max_of_le_right (hC₂ r (Ioo_subset_Icc_self hr))⟩

-- Non-vacuity of the expansion-coefficient theorem: a single mode expanded in itself.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r ^ 2) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r * graetzMode q r := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  obtain ⟨C, hC, -⟩ := graetzMode_bound q
  refine ⟨q, hWall, ?_⟩
  have h := graetz_expansion_coeff (ι := Unit) (fun _ => q) (fun _ => 1) (fun _ => C)
    (graetzMode q) (fun _ => hWall) (fun _ _ _ => rfl) (fun _ r hr => hC r hr)
    (Summable.of_finite) (fun r _ => by
      simp) ()
  simpa using h

-- Non-vacuity of the Nusselt limit for the classical uniform inlet profile `f = 1`,
-- with the first mode alone: all hypotheses hold together and the limit is `q₀/2 ≈ 3.657`.
example : ∃ q₀ : ℝ, Tendsto (graetzLocalNusselt (ι := Unit) (fun _ => q₀) (fun _ => 1))
    atTop (𝓝 (q₀ / 2)) ∧ 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 := by
  obtain ⟨q, -, -, hWall, hFirst⟩ := graetz_first_mode_series
  obtain ⟨C, hC, hCs⟩ := graetzMode_bound q
  exact ⟨q, graetz_series_nusselt_limit (ι := Unit) () (fun _ => q) (fun _ => C) (fun _ => 1) 0
    (fun _ => hWall) hFirst (fun i hi => absurd (Subsingleton.elim i ()) hi)
    continuousOn_const (fun _ _ => one_pos) (fun _ r hr => hC r hr) (fun _ r hr => hCs r hr)
    (fun _ _ => Summable.of_finite)⟩
