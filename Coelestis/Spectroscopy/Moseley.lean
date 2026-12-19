import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Physlib.QuantumMechanics.Hydrogen.Rydberg

/-!
# Moseley scaling for the Kα line (SP-19)

Use the screened one-electron model with atomic number `Z ≥ 2` and principal quantum
numbers 1 and 2. Assume the levels are `Eₙ = −E_R (Z − 1)² / n²`, with fixed `E_R > 0`
and unit screening, and that the emitted photon satisfies `h ν = E₂ − E₁` with
Planck's constant `h > 0`. Here `ν` is the ordinary frequency in cycles per unit time.
In angular-frequency notation the same photon energy would be `ℏ ω` with `ω = 2πν`.

The difference of the two levels contributes the factor 3/4. Taking the nonnegative
square root gives a linear dependence on `Z − 1` and a constant increment from `Z` to
`Z + 1`. Unit screening is a model input. The formula omits fine structure and
element-specific screening.
-/

namespace Coelestis.Spectroscopy

/-- Level energy at positive principal quantum number `n` in the unit-screening model. -/
noncomputable def unitScreenedHydrogenicEnergy (ER : ℝ) (Z n : ℕ) : ℝ :=
  -ER * ((Z : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2

/-- The photon balance for the screened `2 → 1` transition gives the factor 3/4. -/
theorem moseley_kAlpha_frequency {ER h ν : ℝ} {Z : ℕ} (hPlanck : 0 < h)
    (hPhoton : h * ν =
      unitScreenedHydrogenicEnergy ER Z 2 - unitScreenedHydrogenicEnergy ER Z 1) :
    ν = (3 * ER / (4 * h)) * ((Z : ℝ) - 1) ^ 2 := by
  calc
    ν = (unitScreenedHydrogenicEnergy ER Z 2 - unitScreenedHydrogenicEnergy ER Z 1) / h := by
      apply (eq_div_iff hPlanck.ne').2
      rw [mul_comm ν h]
      exact hPhoton
    _ = _ := by norm_num [unitScreenedHydrogenicEnergy] <;> ring

/-- The ordinary Kα frequency has square root proportional to the screened charge. -/
theorem moseley_kAlpha_sqrt_frequency {ER h ν : ℝ} {Z : ℕ}
    (hRydberg : 0 < ER) (hPlanck : 0 < h) (hZ : 2 ≤ Z)
    (hPhoton : h * ν =
      unitScreenedHydrogenicEnergy ER Z 2 - unitScreenedHydrogenicEnergy ER Z 1) :
    Real.sqrt ν = Real.sqrt (3 * ER / (4 * h)) * ((Z : ℝ) - 1) := by
  have hCharge : 0 ≤ (Z : ℝ) - 1 := by
    have hCast : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    linarith
  have hScale : 0 ≤ 3 * ER / (4 * h) := by positivity
  rw [moseley_kAlpha_frequency hPlanck hPhoton, Real.sqrt_mul hScale, Real.sqrt_sq hCharge]

/-- Consecutive elements have the same increment in square-root frequency at fixed
Rydberg energy and Planck constant. -/
theorem moseley_kAlpha_sqrt_frequency_step {ER h : ℝ} {ν : ℕ → ℝ} {Z : ℕ}
    (hRydberg : 0 < ER) (hPlanck : 0 < h) (hZ : 2 ≤ Z)
    (hPhoton : ∀ W : ℕ, 2 ≤ W → h * ν W =
      unitScreenedHydrogenicEnergy ER W 2 - unitScreenedHydrogenicEnergy ER W 1) :
    Real.sqrt (ν (Z + 1)) - Real.sqrt (ν Z) = Real.sqrt (3 * ER / (4 * h)) := by
  have hNext : 2 ≤ Z + 1 := by omega
  rw [moseley_kAlpha_sqrt_frequency hRydberg hPlanck hNext (hPhoton (Z + 1) hNext),
    moseley_kAlpha_sqrt_frequency hRydberg hPlanck hZ (hPhoton Z hZ)]
  push_cast
  ring

/-- Physlib's zero-based levels 0 and 1 in dimension three give the same frequency
when its Rydberg energy is identified with the screened energy scale. -/
theorem moseley_kAlpha_frequency_physlib (H : QuantumMechanics.HydrogenAtom 3)
    {ER : ℝ} {Z : ℕ}
    (hScale : H.rydbergEnergy = ER * ((Z : ℝ) - 1) ^ 2) :
    H.transitionFrequency 0 1 =
      (3 * ER / (4 * (Constants.h : ℝ))) * ((Z : ℝ) - 1) ^ 2 := by
  rw [H.transitionFrequency_eq]
  norm_num [QuantumMechanics.HydrogenAtom.rydbergFrequency,
    QuantumMechanics.HydrogenAtom.levelIndex, hScale] <;> field_simp [Constants.h_ne_zero] <;> ring

end Coelestis.Spectroscopy
