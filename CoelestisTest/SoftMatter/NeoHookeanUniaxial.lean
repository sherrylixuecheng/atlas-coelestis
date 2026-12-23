import Coelestis.SoftMatter.NeoHookeanUniaxial

/-!
# Tests for PS-12 · Neo-Hookean incompressible uniaxial extension

1. **The hypotheses can hold together**: at `λ = 4`, `G = 2` the pressure `p = G/λ = 1/2` makes
   the lateral face traction free, and the axial Cauchy stress `Gλ² − p = 63/2` equals
   `G(λ² − λ⁻¹)`.
2. **Known answers**: `W(λ = 2) = (2/2)(4 + 1 − 3) = 2` for `G = 2`; nominal stress
   `G(λ − λ⁻²) = 7/4` at `λ = 2`, `G = 1`; transverse stretch at `λ = 4` is `1/2`.
3. **Known answer**: the small-strain slope is `3G = 6` for `G = 2`.
-/

namespace Coelestis.SoftMatter.Test

open Coelestis.SoftMatter

/-- The transverse stretch at `λ = 4` is `1/2`. -/
private theorem transverse_four : uniaxialTransverseStretch 4 = 1 / 2 := by
  unfold uniaxialTransverseStretch
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 1: the traction-free hypotheses hold at `λ = 4`, `G = 2`, `p = 1/2`. -/
private theorem traction_free_witness :
    (2 : ℝ) * 4 ^ 2 - 1 / 2 = 2 * (4 ^ 2 - 1 / 4) := by
  have hLateral : (2 : ℝ) * uniaxialTransverseStretch 4 ^ 2 - 1 / 2 = 0 := by
    rw [transverse_four]; norm_num
  exact neoHookean_true_stress_of_traction_free (by norm_num) rfl hLateral

/-- Test 2a: energy along the path at `λ = 2`, `G = 2`. -/
private theorem energy_two : neoHookeanUniaxialEnergy 2 2 = 2 := by
  rw [neoHookeanUniaxialEnergy_eq 2 (by norm_num)]
  norm_num

/-- Test 2b: nominal stress at `λ = 2`, `G = 1`. -/
private theorem nominal_two : neoHookeanNominalStress 1 2 = 7 / 4 := by
  norm_num [neoHookeanNominalStress]

/-- Test 2c: the uniaxial path at `λ = 4` preserves volume: `4 · (1/2) · (1/2) = 1`. -/
private theorem volume_four : (4 : ℝ) * uniaxialTransverseStretch 4 * uniaxialTransverseStretch 4 = 1 :=
  uniaxial_incompressible (by norm_num)

/-- Test 3: small-strain slope `3G = 6` for `G = 2`. -/
private theorem young_two : HasDerivAt (neoHookeanNominalStress 2) 6 1 := by
  have h := (neoHookean_young_modulus 2).2
  norm_num at h
  exact h

end Coelestis.SoftMatter.Test
