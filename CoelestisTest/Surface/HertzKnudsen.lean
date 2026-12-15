import Coelestis.Surface.HertzKnudsen

/-!
# Tests for SF-10 · Hertz–Knudsen impingement flux and sticking-coefficient adsorption rate

1. **The hypotheses can hold together**: `m = k = T = n = 1`, `p = n k T = 1`, `s₀ = 1/2`,
   `θ = 1/2`, `n_sat = 2`, `p_sat = 2`, `α = 1` and `J_evap = α Z(n_sat)` satisfy every
   hypothesis of SF-10.5 to SF-10.7.
2. **Known answer**: in reduced units `m = k = T = 1` the impingement flux at `n = 1` is
   `1 / √(2π)`, the mean speed is `√(8/π)`, and `√(8/π) / 4 = 1 / √(2π)`.
3. **Known answer**: half-filled sites with `s₀ = 1/2` adsorb a quarter of the impinging flux,
   `1 / (4 √(2π))`; the net evaporation flux from `p_sat = 2` into `p = 1` is `1 / √(2π)`.
4. **Known answer of a definition**: the Maxwell–Boltzmann density at rest is
   `(m / 2π k T)^{3/2}`, here `√(1/(2π))³`.
-/

namespace Coelestis.Surface.Test

open Coelestis.Surface Real

/-- Test 1 and 2: impingement flux, mean speed and their quarter relation at `m = k = T = n = 1`. -/
example : impingementFlux 1 1 1 1 = 1 / √(2 * π) ∧ meanSpeed 1 1 1 = √(8 / π) ∧
    √(8 / π) / 4 = 1 / √(2 * π) := by
  have hZ := impingementFlux_eq_pressure (n := 1) (p := 1) one_pos one_pos one_pos (by norm_num)
  have hv := meanSpeed_eq one_pos one_pos one_pos
  have hq := impingementFlux_eq_quarter_meanSpeed (n := 1) one_pos one_pos one_pos
  refine ⟨by simpa using hZ, by simpa using hv, ?_⟩
  rw [← (by simpa using hv : meanSpeed 1 1 1 = √(8 / π)), ← (by simpa using hZ :
    impingementFlux 1 1 1 1 = 1 / √(2 * π))]
  linarith

/-- Test 1 and 3: the Langmuir sticking hypotheses hold and give a quarter of the flux. -/
example : adsorptionRate (langmuirSticking (1 / 2) (1 / 2)) (impingementFlux 1 1 1 1) =
    1 / (4 * √(2 * π)) := by
  have h := (adsorptionRate_langmuir (n := 1) (p := 1) (s₀ := 1 / 2) (θ := 1 / 2) one_pos one_pos
    one_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]
  have : (2 : ℝ) * π * 1 * 1 * 1 = 2 * π := by ring
  rw [this]
  field_simp
  ring

/-- Test 1 and 3: net evaporation flux from a saturated pressure `2` into a vapour at pressure `1`
with `α = 1` and detailed balance `J_evap = Z(n_sat)`. -/
example : impingementFlux 2 1 1 1 - 1 * impingementFlux 1 1 1 1 = 1 / √(2 * π) := by
  have h := hertzKnudsen_netFlux (n := 1) (nSat := 2) (p := 1) (pSat := 2) (α := 1)
    (Jevap := 1 * impingementFlux 2 1 1 1) one_pos one_pos one_pos (by norm_num) (by norm_num) rfl
  rw [one_mul] at h
  rw [h]
  norm_num

/-- Test 4: the density at zero velocity is the normalization constant `√(m / 2π k T)³`. -/
example : maxwellDensity 1 1 1 0 = √(1 / (2 * π)) ^ 3 := by
  simp [maxwellDensity]

/-- Test 4: the density is normalized at `m = k = T = 1` (SF-10.1 with a witness). -/
example : ∫ v, maxwellDensity 1 1 1 v = 1 := integral_maxwellDensity one_pos one_pos one_pos

end Coelestis.Surface.Test
