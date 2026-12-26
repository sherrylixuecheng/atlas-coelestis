import Coelestis.Surface.ReversibleVolcano

/-! Tests for SF-07: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Surface

/-- Non-vacuity: `A = B = 2`, `A' = B' = 1`, `α = β = 1/2`. -/
example : ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
    volcanoTurnover 2 1 2 1 (1 / 2) (1 / 2) x < volcanoTurnover 2 1 2 1 (1 / 2) (1 / 2) x₀ :=
  reversible_volcano_unique_max (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num))

/-- Known value: at `x = 0` the turnover is `(4 - 1)/(2 + 1 + 2 + 1) = 1/2`. -/
example : volcanoTurnover 2 1 2 1 (1 / 2) (1 / 2) 0 = 1 / 2 := by
  norm_num [volcanoTurnover, reversibleTurnover]

/-- At `α = 1`, `β = 0` no maximum exists. -/
example : ¬ ∃ x₀ : ℝ, ∀ x : ℝ,
    volcanoTurnover 2 1 2 1 1 0 x ≤ volcanoTurnover 2 1 2 1 1 0 x₀ := by
  rintro ⟨x₀, h⟩
  have hMono := reversible_no_optimum (A := 2) (A' := 1) (B := 2) (B' := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h (x₀ + 1)) (not_le.mpr (hMono (by linarith)))

end Coelestis.Surface
