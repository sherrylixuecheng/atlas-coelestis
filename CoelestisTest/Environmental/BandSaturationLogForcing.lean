import Coelestis.Environmental.BandSaturationLogForcing

/-!
# Tests for the band-saturation logarithmic forcing law (EG-08)

1. **Known answers of the profile**: `k(ν₀) = k₀` at the line centre and `k(ν₀ + ℓ) = k₀ / e`
   one wing width away.
2. **Known answer of the band absorption**: with no absorber, `A(0) = 0`.
3. **The hypotheses can hold together**: `k₀ = ℓ = 1`, `ν₀ = 0`, `C = e` satisfy the hypotheses
   of every theorem; the saturated set then has measure exactly `2` (since `log e = 1`).
4. **Threshold**: at `C k₀ = 1` only the line centre is optically thick, a null set.
5. **Theorems applied**: the band integral, the doubling limit and the scale limit for the
   witness parameters.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Coelestis.Environmental.Test

open Coelestis.Environmental

/-- The absorption coefficient peaks at `k₀` on the line centre. -/
example (k₀ ℓ ν₀ : ℝ) : absorptionCoeff k₀ ℓ ν₀ ν₀ = k₀ := by
  simp [absorptionCoeff]

/-- One wing width from the centre the coefficient has dropped by the factor `e`. -/
example (k₀ ℓ ν₀ : ℝ) (hℓ : 0 < ℓ) : absorptionCoeff k₀ ℓ ν₀ (ν₀ + ℓ) = k₀ * Real.exp (-1) := by
  simp [absorptionCoeff, abs_of_pos hℓ, hℓ.ne']

/-- With no absorber nothing is absorbed. -/
example (k₀ ℓ ν₀ : ℝ) : bandAbsorption k₀ ℓ ν₀ 0 = 0 := by
  simp [bandAbsorption]

/-- Witness: `k₀ = ℓ = 1`, `C = e` gives `C k₀ ≥ 1`; the optically thick band has width `2`. -/
example : volume {ν : ℝ | 1 ≤ Real.exp 1 * absorptionCoeff 1 1 0 ν} = ENNReal.ofReal 2 := by
  have hThick : (1 : ℝ) ≤ Real.exp 1 * 1 := by
    rw [mul_one]; exact Real.one_le_exp zero_le_one
  rw [saturatedWidth_eq 1 1 0 (Real.exp 1) one_pos hThick, mul_one, Real.log_exp]
  norm_num

/-- At the threshold `C k₀ = 1` the optically thick set is null. -/
example : volume {ν : ℝ | 1 ≤ 1 * absorptionCoeff 1 1 0 ν} = 0 := by
  rw [saturatedWidth_eq 1 1 0 1 one_pos (by norm_num)]
  simp

/-- The band integral and the integrability theorem apply to the witness. -/
example : bandAbsorption 1 1 0 (Real.exp 1) =
    2 * ∫ u in (0 : ℝ)..Real.exp 1, (1 - Real.exp (-u)) / u := by
  rw [bandAbsorption_eq_integral 1 1 0 (Real.exp 1) one_pos one_pos (Real.exp_pos 1), mul_one,
    mul_one]

example : Integrable (fun ν => 1 - Real.exp (-(Real.exp 1 * absorptionCoeff 1 1 0 ν))) :=
  bandAbsorption_integrable 1 1 0 (Real.exp 1) one_pos one_pos (Real.exp_pos 1).le

/-- Doubling the absorber adds asymptotically `2 log 2` for a unit-width band. -/
example : Tendsto (fun C => bandAbsorption 1 1 0 (2 * C) - bandAbsorption 1 1 0 C) atTop
    (𝓝 (2 * Real.log 2)) := by
  simpa using bandAbsorption_doubling_tendsto 1 1 0 one_pos one_pos

/-- Multiplying by `e` adds asymptotically `2ℓ`. -/
example (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Tendsto (fun C => bandAbsorption 1 ℓ 0 (Real.exp 1 * C) - bandAbsorption 1 ℓ 0 C) atTop
      (𝓝 (2 * ℓ)) := by
  simpa using bandAbsorption_scale_tendsto 1 ℓ 0 (Real.exp 1) one_pos hℓ (Real.exp_pos 1)

end Coelestis.Environmental.Test
