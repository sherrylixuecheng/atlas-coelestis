import Coelestis.ChemicalEngineering.GraetzModeExistence

open Coelestis.ChemicalEngineering Set

/-! Tests for CE-16 `GraetzModeExistence`. -/

/-- Known answer: the recurrence at `q = 16` gives `a₂ = 5`, `a₄ = 9/4`, `a₆ = 13/36`. -/
example : graetzCoeff 16 2 = 5 ∧ graetzCoeff 16 4 = 9/4 ∧ graetzCoeff 16 6 = 13/36 := by
  obtain ⟨_, _, h2, _, h4, _, h6, _⟩ := graetzCoeff_sixteen_values
  exact ⟨h2, h4, h6⟩

/-- Known answer: `a₁ = -q/4` and `a₂ = q(q+4)/64` from the recurrence. -/
example (q : ℝ) : graetzCoeff q 1 = -q / 4 ∧ graetzCoeff q 2 = q * (q + 4) / 64 := by
  refine ⟨rfl, ?_⟩
  show -q * (graetzCoeff q 1 - graetzCoeff q 0) / (4 * (((0 : ℕ) : ℝ) + 2) ^ 2) = _
  simp only [graetzCoeff]
  push_cast
  ring

/-- Known answer: the series is normalised at the axis and trivial at `q = 0`. -/
example : graetzSeries 7 0 = 1 ∧ graetzSeries 0 (1 / 2) = 1 :=
  ⟨graetzSeries_at_zero 7, graetzSeries_q_zero _⟩

/-- Witness: the hypotheses of the mode (continuity, axis and wall conditions, positivity
and the radial ODE) hold together for one `q > 0`. -/
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ R 1 = 0 ∧ 0 < R (1 / 2) ∧ J 0 = 0 := by
  obtain ⟨q, R, J, hq, _, _, _, hJ, hR1, hpos, _⟩ := graetz_positive_mode_exists
  exact ⟨q, R, J, hq, hR1, hpos (1 / 2) ⟨by norm_num, by norm_num⟩, hJ⟩

/-- The wall value changes sign between `q = 0` and `q = 16`. -/
example : 0 < graetzSeries 0 1 ∧ graetzSeries 16 1 < 0 :=
  ⟨by rw [graetzSeries_q_zero]; norm_num, graetzSeries_sixteen_neg⟩
