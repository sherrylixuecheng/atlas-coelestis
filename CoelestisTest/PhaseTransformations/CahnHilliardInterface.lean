import Coelestis.PhaseTransformations.CahnHilliardInterface

/-!
# Tests for PT-11 · Cahn–Hilliard interface profile and tension

1. **The hypotheses can hold together**: `κ = 1`, `W = 4` satisfy `0 < κ`, `0 < W`; the profile
   `tanh(x/ξ)` with `ξ = √(1/4) = 1/2` is then a stationary profile.
2. **Known answer (width)**: `ξ = √(κ/W)`: `√(1/4) = 1/2`, `√(2/8) = 1/2`, `√(1/1) = 1`.
   With `κ = W = 1` the width `√2` (that of the `√(2κ/W)` normalisation) does *not* solve
   `2κc'' = Δf'(c)` for this `Δf`.
3. **Known answer (double well and profile)**: `Δf(0) = W`, so `Δf(0) = 4` for `W = 4`; the
   profile passes through the midpoint `c(0) = 0`.
4. **Known answer (tension)**: `κ = 1`, `W = 4`: `√(κW) = 2`, so `∫₋₁¹ √(κΔf) dc = 8/3` and
   `σ = 16/3`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 1: the hypotheses hold together and give a stationary profile. -/
example : IsCahnHilliardInterface 1 4 (tanhProfile (interfaceWidth 1 4)) :=
  tanhProfile_isCahnHilliardInterface (by norm_num) (by norm_num)

/-- Test 2: `√(1/4) = 1/2`, `√(2/8) = 1/2`, `√(1/1) = 1`. -/
example : interfaceWidth 1 4 = 1 / 2 ∧ interfaceWidth 2 8 = 1 / 2 ∧ interfaceWidth 1 1 = 1 := by
  have h : √((1 : ℝ) / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨h, ?_, by simp [interfaceWidth]⟩
  rw [interfaceWidth, show (2 : ℝ) / 8 = 1 / 4 by norm_num, h]

/-- Test 2: the width `√2` does not solve the equation for `κ = W = 1`. -/
example : ¬ IsCahnHilliardInterface 1 1 (tanhProfile √2) := by
  rw [tanhProfile_isCahnHilliardInterface_iff (by norm_num) (by norm_num) (by positivity)]
  simp [interfaceWidth]

/-- Test 3: `Δf(0) = 4` for `W = 4`, and `c(0) = 0`. -/
example : doubleWell 4 0 = 4 ∧ tanhProfile (interfaceWidth 1 4) 0 = 0 := by
  constructor
  · norm_num [doubleWell]
  · simp [tanhProfile]

/-- Test 4: `∫₋₁¹ √(Δf) dc = 8/3` and `σ = 16/3` for `κ = 1`, `W = 4`. -/
example : ∫ c in (-1 : ℝ)..1, √(1 * doubleWell 4 c) = 8 / 3 ∧
    squareGradientTension 1 4 (tanhProfile (interfaceWidth 1 4)) = 16 / 3 := by
  have h : √((1 : ℝ) * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [integral_sqrt_doubleWell (by norm_num) (by norm_num),
    squareGradientTension_tanhProfile (by norm_num) (by norm_num), h]
  norm_num

end Coelestis.PhaseTransformations.Test
