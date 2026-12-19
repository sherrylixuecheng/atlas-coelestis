import Coelestis.Electromagnetism.GaussianBeam

/-!
# Tests for EL-28 · Gaussian beams and ABCD ray-transfer matrices

1. **The hypotheses can hold together** (the statements are not vacuous): `k = 2`, `w₀ = 1` are
   positive, give `z_R = 1 > 0`, and `q₀ = i` has positive imaginary part, so the beam solves the
   paraxial equation everywhere; `z = 1 ≠ 0` is admissible for the curvature radius; free space and the
   thin lens have determinant one; `λ = π` gives `k = 2`. These are numerical values in a chosen
   consistent unit system; Lean does not encode physical dimensions.
2. **Known answers**:
   - `z_R = 1`, `w(1) = √2`, `R(1) = 2`, Gouy phase `ψ(1) = π/4` for `k = 2`, `w₀ = 1`;
   - on axis at the waist `u(0, 0, 0) = 1/(i z_R) = −i`;
   - free space then free space is free space over the summed distance, and `[[1, 3], [0, 1]]` maps
     `i` to `3 + i`;
   - the magnifier `[[2, 0], [0, 1/2]]` (determinant one) maps `i` to `4i`, while the reflection
     `[[1, 0], [0, −1]]` (determinant `−1`) maps `i` to `−i`, so the determinant hypothesis of
     `im_abcd_pos` cannot be dropped;
   - a lens of focal length `f` makes a plane wavefront at a waist (`1/q = −i/z_R`) converge:
     `Re (1/q') = −1/f`.
-/

namespace Coelestis.Electromagnetism.GaussianBeamTest

open Coelestis.Electromagnetism Complex

example : rayleighRange 2 1 = 1 := by norm_num [rayleighRange]

example : 0 < rayleighRange 2 1 := rayleighRange_pos (by norm_num) (by norm_num)

example : rayleighRange 2 1 = Real.pi * 1 ^ 2 / Real.pi :=
  rayleighRange_wavelength Real.pi_pos.ne' (by field_simp)

example : beamWidth 2 1 1 = Real.sqrt 2 := by norm_num [beamWidth, rayleighRange]

example : curvatureRadius 2 1 1 = 2 := by norm_num [curvatureRadius, rayleighRange]

example : gouyPhase 2 1 1 = Real.pi / 4 := by norm_num [gouyPhase, rayleighRange]

/-- Non-vacuity: the waist beam with `q₀ = i` solves the paraxial equation everywhere. -/
example (x y z : ℝ) : paraxialOp 2 (gaussianBeam 2 I) x y z = 0 :=
  gaussianBeam_paraxial_of_im_pos 2 (by simp) x y z

/-- On axis at the waist the envelope is `1/(i z_R) = −i`. -/
example : gaussianBeam 2 I 0 0 0 = -I := by simp [gaussianBeam]

/-- The Kogelnik decomposition with admissible hypotheses (`k = 2`, `w₀ = 1`, `z = 1`). -/
example : (beamParam (rayleighRange 2 1) 1)⁻¹
    = ((curvatureRadius 2 1 1)⁻¹ : ℝ) - I * ((2 / (2 * beamWidth 2 1 1 ^ 2) : ℝ) : ℂ) :=
  inv_beamParam (by norm_num) (by norm_num) one_ne_zero

example : (freeSpace 1).det = 1 ∧ (thinLens 1).det = 1 := ⟨det_freeSpace 1, det_thinLens 1⟩

example (d₁ d₂ : ℝ) : freeSpace d₁ * freeSpace d₂ = freeSpace (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [freeSpace, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

example : abcd (freeSpace 3) I = 3 + I := by rw [abcd_freeSpace]; push_cast; ring

/-- A magnifier of determinant one maps `i` to `4i`. -/
example : abcd !![2, 0; 0, 1/2] I = 4 * I := by
  simp [abcd]; field_simp; norm_num

example : (!![(2 : ℝ), 0; 0, 1/2]).det = 1 := by simp [Matrix.det_fin_two_of]

/-- A reflection (determinant `−1`) maps `i` to `−i`: the determinant hypothesis is needed. -/
example : abcd !![1, 0; 0, -1] I = -I := by simp [abcd, div_neg]

/-- A thin lens imposes curvature `−1/f` on a beam at its waist. -/
example (f : ℝ) : ((abcd (thinLens f) I)⁻¹).re = -f⁻¹ := by
  rw [inv_abcd_thinLens f I_ne_zero]; simp

end Coelestis.Electromagnetism.GaussianBeamTest
