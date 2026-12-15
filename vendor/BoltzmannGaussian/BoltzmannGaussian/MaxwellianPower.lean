import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Maxwellian powers and fixed-datum normalization

Exact algebra used by Papers A and X. No Boltzmann-specific analytic input is used.
-/

namespace BoltzmannGaussian

/-- The local-Maxwellian power gap in its two equivalent forms. -/
theorem maxwellianPowerGapIff {α β Th Tc : ℝ} (hTh : 0 < Th) (hTc : 0 < Tc) :
    β / Tc > α / Th ↔ β * Th > α * Tc := by
  change α / Th < β / Tc ↔ α * Tc < β * Th
  exact div_lt_div_iff₀ hTh hTc

/-- Scalar normalization underlying the fixed weighted datum. -/
theorem fixedDatumNormalization {a b : ℝ} (hpos : 0 < a + b) :
    a / (a + b) + b / (a + b) = 1 := by
  field_simp

/-- Exact cancellation of the velocity weight in `N⁻¹ w⁻¹ φ`. -/
theorem fixedDatumWeightCancellation {N w φ : ℝ} (hN : N ≠ 0) (hw : w ≠ 0) :
    w * (N⁻¹ * w⁻¹ * φ) = φ / N := by
  field_simp

end BoltzmannGaussian
