import Coelestis.AMOPhysics.RamseyFringes

/-!
# Tests for AM-21 · Ramsey separated oscillatory fields

1. **The hypotheses can hold together** (the statements are not vacuous): `Ω = 1` is a nonzero
   Rabi frequency; `Ω = 1`, `τ = π/2` is a pair of `π/2` pulses (`Ωτ = π/2`); `T = 1 > 0` is a
   dark time for the fringe-width statements; and `Ω = π/(2τ)` satisfies `Ωτ = π/2` for every
   `τ > 0` (the family used in the short-pulse limit).
2. **Known answers**:
   * the exact finite-pulse formula at `δ = 0`, `Ω = 1`, `τ = π/2` evaluates to `1` directly
     (`sin(π/4) = cos(π/4) = √2/2`), and the Ramsey probability of two resonant `π/2` pulses is `1`
     for every dark time;
   * a resonant `π` pulse pair (`Ωτ = π`, total area `2π`) returns the system: `P = 0`;
   * the ideal fringe is `1` at `δ = 0`, `0` at `δT = π` (here `δ = π`, `T = 1`) and `1/2` at
     `δT = π/2`;
   * the free evolution at `δ = 0` is the identity.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics Real

/-- Test 1: a nonzero Rabi frequency with `π/2` pulses and a positive dark time exists. -/
example : ∃ Ω τ T : ℝ, Ω ≠ 0 ∧ Ω * τ = π / 2 ∧ 0 < T :=
  ⟨1, π / 2, 1, one_ne_zero, by ring, one_pos⟩

/-- Test 1: the short-pulse family `Ω = π/(2τ)` has pulse area `π/2` for every `τ > 0`. -/
example (τ : ℝ) (hτ : 0 < τ) : π / (2 * τ) * τ = π / 2 := by
  field_simp

/-- Test 2: the exact finite-pulse formula at resonance with `π/2` pulses is `1`, computed directly
from the closed form. -/
example (T : ℝ) : ramseyExact 0 1 (π / 2) T = 1 := by
  rw [ramseyExact, show (0 : ℝ) ^ 2 + 1 ^ 2 = 1 by norm_num, Real.sqrt_one,
    show 1 * (π / 2) / 2 = π / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [zero_mul, zero_div, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, mul_one,
    div_one, one_pow]
  nlinarith [h2]

/-- Test 2: two resonant `π/2` pulses give complete transfer, whatever the dark time. -/
example : ramseyProb 0 1 (π / 2) 7 = 1 :=
  ramseyProb_resonant_eq_one 1 (π / 2) 7 (by ring)

/-- Test 2: a resonant pair of `π` pulses (area `2π`) gives `P = 0`. -/
example (T : ℝ) : ramseyProb 0 1 π T = 0 := by
  rw [ramseyProb_resonant 1 π T one_ne_zero, one_mul, Real.sin_pi]
  ring

/-- Test 2: the ideal fringe is `1` on resonance. -/
example (T : ℝ) : ramseyFringe 0 T = 1 := by
  simp [ramseyFringe]

/-- Test 2: the ideal fringe vanishes at `δT = π`. -/
example : ramseyFringe π 1 = 0 := by
  rw [ramseyFringe, mul_one, Real.cos_pi_div_two]
  ring

/-- Test 2: the ideal fringe is at half maximum for `δT = π/2`. -/
example : ramseyFringe (π / 2) 1 = 1 / 2 := by
  rw [ramseyFringe, show π / 2 * 1 / 2 = π / 4 by ring, Real.cos_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Test 2: with no detuning the dark interval does nothing. -/
example (T : ℝ) : freeEvolution 0 T = 1 := by
  rw [freeEvolution_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Coelestis.AMOPhysics.Test
