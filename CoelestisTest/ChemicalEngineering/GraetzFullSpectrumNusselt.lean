import Coelestis.ChemicalEngineering.GraetzFullSpectrumNusselt

open Coelestis.ChemicalEngineering Set Filter
open scoped Topology

-- Non-vacuity: the classical uniform inlet `f = 1` satisfies the hypotheses, and the
-- full-spectrum series has limiting Nusselt number `q₀/2 ∈ (3.6565, 3.657)`.
example : ∃ q₀ : ℝ, Tendsto (graetzLocalNusselt (fun q : {q : ℝ // graetzSeries q 1 = 0} => q.1)
    (fun _ => 1)) atTop (𝓝 (q₀ / 2)) ∧ 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 := by
  obtain ⟨q₀, -, -, h, h1, h2⟩ :=
    graetz_full_spectrum_nusselt_limit (fun _ => 1) continuous_const (fun _ _ => one_pos)
  exact ⟨q₀, h, h1, h2⟩

-- Known answer: the first mode has weighted norm at least `1/(4 q₀²)`, a positive number.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧
    0 < ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  refine ⟨q, hWall, ?_⟩
  have h := graetz_mode_norm_lower q hWall
  by_contra hle
  push Not at hle
  have hq2 : 0 ≤ 4 * q ^ 2 := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hq2 hle]

-- Known answer: the slope bound at `q = 0`, `r = 1` reads `|Y'(1; 0)| · 2 ≤ 4 e⁸`.
example : |graetzModeSlope 0 1| ≤ 4 * Real.exp 8 := by
  have h := graetzModeSlope_abs_le 0 1 ⟨one_pos, one_lt_two⟩
  norm_num at h ⊢
  exact h
