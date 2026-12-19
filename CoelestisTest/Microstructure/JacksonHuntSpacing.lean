import CoelestisStatements.Microstructure.JacksonHuntSpacing

/-!
# Tests for the Jackson–Hunt eutectic spacing

1. **The hypotheses can hold together**: `K₁ = 1`, `K₂ = 4`, `V = 1` and `λ = 2` are positive and
   satisfy `λ² V = K₂ / K₁`.
2. **Known answer, spacing**: `√(4 / (1 · 1)) = 2`.
3. **Known answer, undercooling**: `ΔT(2) = 1 · 1 · 2 + 4 / 2 = 4 = 2 √(1 · 4 · 1)`, while
   `ΔT(1) = 5` and `ΔT(4) = 5` are larger.

This file imports the statement module while the proof is pending; switch the import to
`Coelestis.Microstructure.JacksonHuntSpacing` when the proof lands.
-/

namespace Coelestis.Microstructure.Test

open Coelestis.Microstructure

/-- Test 1: joint witness of the hypotheses and of the extremum condition. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) ^ 2 * 1 = 4 / 1 := by
  norm_num

/-- Test 2: the extremum spacing for `K₁ = 1`, `K₂ = 4`, `V = 1` is `2`. -/
example : eutecticSpacing 1 4 1 = 2 := by
  rw [eutecticSpacing, show (4 : ℝ) / (1 * 1) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 3: undercooling values at `λ = 2` (the minimum), `λ = 1` and `λ = 4`. -/
example : eutecticUndercooling 1 4 1 2 = 4 ∧ eutecticUndercooling 1 4 1 1 = 5 ∧
    eutecticUndercooling 1 4 1 4 = 5 := by
  norm_num [eutecticUndercooling]

/-- Test 3 (continued): the minimum value `2 √(K₁ K₂ V)` is `4` here. -/
example : 2 * Real.sqrt (1 * 4 * 1) = (4 : ℝ) := by
  rw [show (1 : ℝ) * 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Coelestis.Microstructure.Test
