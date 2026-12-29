import Coelestis.Electromagnetism.CubeCentredChargeFlux

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- Arithmetic check only (uses no project definition or theorem): the positivity side
conditions for half-width `1` and `ε₀ = 1`. The theorem witnesses are the next two examples,
which apply `cubeFlux_eq` and `cubeFlux_SI` to the cube `[−1, 1]³`. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos⟩

example : cubeFlux 1 = 4 * Real.pi := cubeFlux_eq 1 one_pos

example : 2 / (4 * Real.pi * 1) * cubeFlux 1 = 2 / 1 :=
  cubeFlux_SI 2 1 1 one_pos one_pos

/-- Known answer: at the centre of the top face of the unit cube the normal field is 1/1² = 1. -/
example : faceIntegrand 1 0 0 = 1 := by
  simp [faceIntegrand]

/-- Known answer: the field component at (0, 0, 1) is 1, and on the bottom face the outward
normal component −E_z(0, 0, −1) is also 1. -/
example : coulombFieldZ 0 0 1 = 1 ∧ -coulombFieldZ 0 0 (-1) = 1 := by
  simp [coulombFieldZ, coulombNorm]

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Non-vacuity: an off-centre box enclosing the charge satisfies the hypotheses, flux 4π. -/
example : boxFlux (-1) (-3) (-1) 2 1 5 = 4 * Real.pi :=
  boxFlux_eq_four_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Known answer: a box beside the charge (`1 ≤ x ≤ 2`) carries zero flux. -/
example : boxFlux 1 0 0 2 1 1 = 0 :=
  boxFlux_eq_zero (by norm_num) (by norm_num) (by norm_num) fun x y z hx _ _ => by
    have : 1 ≤ x := hx.1
    nlinarith [sq_nonneg y, sq_nonneg z]

/-- Known answer: SI flux of charge 2 with ε₀ = 1 through an enclosing box is 2. -/
example : 2 / (4 * Real.pi * 1) * boxFlux (-1) (-1) (-1) 1 1 1 = 2 / 1 :=
  boxFlux_SI 2 1 one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Coelestis.Electromagnetism
