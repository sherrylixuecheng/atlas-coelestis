import Coelestis.Microstructure.RayleighPlateauArea

/-!
# Tests for the Rayleigh–Plateau energy criterion (MK-??, proposed; not registered)

1. **The hypotheses can hold together** (the statements are not vacuous): `R = 1`, `k = 1/2`
   satisfies `k R < 1`; `R = 1`, `k = 2` satisfies `k R > 1`; `ε = 1/10` satisfies `|ε| ≤ 1`.
2. **Known answers**: `λ(1) = 2π`; the amplitude `a = √3 / √(1 + 2²/2) = 1` at `R = √3`, `ε = 2`;
   the unperturbed radius is `R`; for `R = k = 1` the volume is `2π²` for every `ε` and the
   unperturbed area is `4π²`; for `R = 1`, `k = 1/2` the second-order coefficient
   `(π R λ / 2)((k R)² − 1)` equals `−3π²/2` (≈ −14.80, matching the numerical
   `(A(ε) − A(0))/ε² ≈ −14.77` at `ε = 0.1` in the gap audit).
-/

namespace Coelestis.Microstructure.Test.RayleighPlateau

open Coelestis.Microstructure

/-- Witness for the long-wave (unstable) case: `R = 1`, `k = 1/2`. -/
example : ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
    lateralArea 1 (1 / 2) ε < lateralArea 1 (1 / 2) 0 :=
  lateralArea_decreases_of_long_wave 1 (1 / 2) one_pos (by norm_num) (by norm_num)

/-- Witness for the short-wave (stable) case: `R = 1`, `k = 2`. -/
example : ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → lateralArea 1 2 0 < lateralArea 1 2 ε :=
  lateralArea_increases_of_short_wave 1 2 one_pos two_pos (by norm_num)

/-- Witness for the second-order estimate at `ε = 1/10`. -/
example : |lateralArea 1 (1 / 2) (1 / 10) - lateralArea 1 (1 / 2) 0 -
      Real.pi * 1 * wavePeriod (1 / 2) / 2 * (((1 / 2) * 1) ^ 2 - 1) * (1 / 10) ^ 2| ≤
    2 * Real.pi * wavePeriod (1 / 2) * (1 + 1 ^ 3 * (1 / 2) ^ 2 + 1 ^ 5 * (1 / 2) ^ 4) *
      (1 / 10) ^ 4 :=
  lateralArea_second_order 1 (1 / 2) one_pos (by norm_num) (1 / 10)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; norm_num)

/-- Known answer: one wavelength at `k = 1` is `2π`. -/
example : wavePeriod 1 = 2 * Real.pi := by
  simp [wavePeriod]

/-- Known answer: `√3 / √(1 + 2²/2) = 1`. -/
example : perturbationAmplitude (Real.sqrt 3) 2 = 1 := by
  have h : (1 : ℝ) + 2 ^ 2 / 2 = 3 := by norm_num
  rw [perturbationAmplitude, h]
  exact div_self (Real.sqrt_pos.2 (by norm_num)).ne'

/-- Known answer: without perturbation the radius is `R`. -/
example (k z : ℝ) : perturbedRadius 1 k 0 z = 1 := by
  simp [perturbedRadius, perturbationAmplitude]

/-- Known answer: the enclosed volume of one period at `R = k = 1` is `2π²` for every `ε`. -/
example (ε : ℝ) : enclosedVolume 1 1 ε = 2 * Real.pi ^ 2 := by
  rw [enclosedVolume_eq 1 1 ε one_pos, wavePeriod]
  ring

/-- Known answer: the unperturbed lateral area of one period at `R = k = 1` is `4π²`. -/
example : lateralArea 1 1 0 = 4 * Real.pi ^ 2 := by
  rw [lateralArea_unperturbed 1 1 one_pos one_pos, wavePeriod]
  ring

/-- Known answer: at `R = 1`, `k = 1/2` the second-order coefficient is `−3π²/2`. -/
example : Real.pi * 1 * wavePeriod (1 / 2) / 2 * (((1 / 2) * 1) ^ 2 - 1) =
    -(3 / 2) * Real.pi ^ 2 := by
  rw [wavePeriod]
  ring

end Coelestis.Microstructure.Test.RayleighPlateau
