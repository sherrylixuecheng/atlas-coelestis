import Coelestis.NuclearPhysics.DeuteronSquareWell
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for NP-28 · Deuteron in a square well: bound-state condition

1. **The hypotheses can hold together**: `ħ = μ = R = 1`, `V₀ = π²` satisfies
   `π²/8 < V₀ R² ≤ 9π²/8`, so `deuteron_bound_existsUnique` applies and a bound state exists.
2. **Known answer**: `K = √(2·1·(3 − 1))/1 = 2` for `ħ = μ = 1`, `V₀ = 3`, `E = −1`.
3. **Known answer**: the potential is `−2` inside a well of depth `2` and `0` outside.
4. **Known answer**: a too-shallow well (`ħ = μ = R = V₀ = 1`, since `π²/8 > 1`) has no bound state.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics Real

/-- Test 1: the window `π²/8 < V₀R² ≤ 9π²/8` is nonempty, giving exactly one bound state. -/
example : ∃! E, IsSWaveBoundState 1 1 (π ^ 2) 1 E := by
  have h := pow_pos Real.pi_pos 2
  exact deuteron_bound_existsUnique one_pos one_pos h one_pos (by linarith) (by linarith)

/-- Test 2: `K = 2`. -/
example : wellWaveNumber 1 1 3 (-1) = 2 := by
  rw [wellWaveNumber, show (2 : ℝ) * 1 * (3 + -1) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), div_one]

/-- Test 3: the square-well potential inside and outside. -/
example : squareWellPotential 2 1 0 = -2 ∧ squareWellPotential 2 1 3 = 0 := by
  constructor
  · rw [squareWellPotential, if_pos (by norm_num)]
  · rw [squareWellPotential, if_neg (by norm_num)]

/-- Test 4: no bound state when `V₀R² = 1 < π²/8`. -/
example : ¬ ∃ E, IsSWaveBoundState 1 1 1 1 E := by
  rw [deuteron_bound_exists_iff one_pos one_pos one_pos one_pos]
  intro h
  nlinarith [Real.pi_gt_three]

end Coelestis.NuclearPhysics.Test
