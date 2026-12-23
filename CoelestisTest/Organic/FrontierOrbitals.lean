import Coelestis.Organic.FrontierOrbitals

/-!
# Tests for OR-01 · Frontier molecular orbital theory at the Hückel level

1. **The hypotheses can hold together**: `α₁ = 0 < α₂ = 2` satisfies the nondegeneracy hypothesis
   of `fmo_stabilization_bounds`, for any coupling, e.g. `β = 1`.
2. **Known answer (ethylene)**: two equal orbitals `α₁ = α₂ = 0` with `β = −1` (Hückel units) give
   `E₋ = −1`, `E₊ = 1`, and `E = −1` solves the secular equation.
3. **Known answer (nondegenerate pair)**: `α₁ = 0`, `α₂ = 2`, `β = 1` give `E₋ = 1 − √2`, so the
   stabilization is `√2 − 1 ≈ 0.414`, between `β²/Δ − β⁴/Δ³ = 3/8` and `β²/Δ = 1/2`.
-/

namespace Coelestis.Organic.Test

open Coelestis.Organic

/-- Test 1: the gap hypothesis can hold, and then both bounds are available. -/
example : (0 : ℝ) < 2 ∧
    (1 : ℝ) ^ 2 / (2 - 0) - 1 ^ 4 / (2 - 0) ^ 3 ≤ 0 - fmoLower 0 2 1 ∧
      0 - fmoLower 0 2 1 ≤ (1 : ℝ) ^ 2 / (2 - 0) :=
  ⟨by norm_num, fmo_stabilization_bounds 0 2 1 (by norm_num)⟩

/-- Test 2: ethylene levels `α ∓ |β|` with `α = 0`, `β = −1`. -/
private theorem ethylene_lower : fmoLower 0 0 (-1) = -1 := by
  norm_num [fmoLower]

private theorem ethylene_upper : fmoUpper 0 0 (-1) = 1 := by
  norm_num [fmoUpper]

/-- The ethylene bonding level solves the secular determinant directly. -/
example : (fmoHamiltonian 0 0 (-1) - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  simp [Matrix.det_fin_two, fmoHamiltonian]

/-- Ethylene with four electrons: no net orbital-energy change, `2(−1) + 2(1) = 0`. -/
example : 2 * fmoLower 0 0 (-1) + 2 * fmoUpper 0 0 (-1) = 0 := by
  rw [ethylene_lower, ethylene_upper]; norm_num

/-- Test 3: the nondegenerate pair `α₁ = 0`, `α₂ = 2`, `β = 1` has `E₋ = 1 − √2`. -/
private theorem pair_lower : fmoLower 0 2 1 = 1 - Real.sqrt 2 := by
  norm_num [fmoLower]

/-- Its stabilization `√2 − 1` lies strictly inside `[3/8, 1/2]`. -/
example : (3 : ℝ) / 8 < 0 - fmoLower 0 2 1 ∧ 0 - fmoLower 0 2 1 < 1 / 2 := by
  rw [pair_lower]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

end Coelestis.Organic.Test
