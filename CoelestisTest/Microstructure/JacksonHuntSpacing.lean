import Coelestis.Microstructure.JacksonHuntSpacing

/-!
# Tests for the Jackson–Hunt eutectic spacing

1. **The hypotheses can hold together**: `K₁ = 1`, `K₂ = 4`, `V = 1` and `λ = 2` are positive and
   satisfy `λ² V = K₂ / K₁`.
2. **Known answer, spacing**: `√(4 / (1 · 1)) = 2`.
3. **Known answer, undercooling**: `ΔT(2) = 1 · 1 · 2 + 4 / 2 = 4 = 2 √(1 · 4 · 1)`, while
   `ΔT(1) = 5` and `ΔT(4) = 5` are larger.

4. **The theorems on these data**: `λ = 2` is a critical point and the global minimum, and
   `λ = 1` is not a critical point.
-/

set_option autoImplicit false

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

/-- Test 4a: `deriv_eutecticUndercooling_eq_zero_iff` at `λ = 2`: the derivative vanishes. -/
example : deriv (eutecticUndercooling 1 4 1) 2 = 0 :=
  (deriv_eutecticUndercooling_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-- Test 4b: at `λ = 1` the derivative does not vanish (`1² · 1 ≠ 4`). -/
example : deriv (eutecticUndercooling 1 4 1) 1 ≠ 0 := by
  rw [Ne, deriv_eutecticUndercooling_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Test 4c: `eutecticUndercooling_isMin_iff` at `λ = 2`: `ΔT(2) ≤ ΔT(μ)` for every `μ > 0`,
in particular `4 ≤ ΔT(3) = 3 + 4/3`. -/
example : eutecticUndercooling 1 4 1 2 ≤ eutecticUndercooling 1 4 1 3 :=
  (eutecticUndercooling_isMin_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num) 3 (by norm_num)

/-- Test 5: `existsUnique_eutecticSpacing` for `K₁ = 1`, `K₂ = 4`, `V = 1`: any positive
minimizing spacing equals `2`. -/
example (lam : ℝ) (hlam : 0 < lam ∧ ∀ mu : ℝ, 0 < mu →
    eutecticUndercooling 1 4 1 lam ≤ eutecticUndercooling 1 4 1 mu) : lam = 2 := by
  obtain ⟨_, _, huniq⟩ := existsUnique_eutecticSpacing (K₁ := 1) (K₂ := 4) (V := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < 2 ∧ ∀ mu : ℝ, 0 < mu →
      eutecticUndercooling 1 4 1 2 ≤ eutecticUndercooling 1 4 1 mu :=
    ⟨by norm_num, (eutecticUndercooling_isMin_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr (by norm_num)⟩
  rw [huniq lam hlam, huniq 2 h2]

end Coelestis.Microstructure.Test
