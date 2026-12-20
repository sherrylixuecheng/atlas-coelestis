import Coelestis.ClassicalMechanics.KeplerThirdLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CM-01 extension · Tests for Kepler's third law

**Non-vacuity.** With `m = k = 1`, the unit circular orbit `r(t) = (cos t, sin t, 0)`,
`v(t) = (-sin t, cos t, 0)` is a Kepler motion with `L = (0, 0, 1) ≠ 0`, energy `-1/2 < 0`,
Laplace–Runge–Lenz vector `0` (so the angle hypothesis holds for any `θ`) and
`|r × v| / |r|² = 1`. The polar angle `θ(t) = t` therefore satisfies every hypothesis of
`kepler_third_law`, and one revolution from `t₀ = 0` takes `T = 2π`.

**Known answers.** `a = -k/(2E)`: `a = 1` for `k = 1`, `E = -1/2`, and `a = 25/14` for
`k = 1`, `E = -7/25`. The orbit integral at `e = 0` is `2π`.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix

private noncomputable def circR (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]
private noncomputable def circV (t : ℝ) : Fin 3 → ℝ := ![-Real.sin t, Real.cos t, 0]

private theorem keplerNorm_circR (t : ℝ) : keplerNorm (circR t) = 1 := by
  simp [keplerNorm, circR, dotProduct, Fin.sum_univ_three, ← sq, Real.cos_sq_add_sin_sq]

private theorem keplerNorm_e1 : keplerNorm ![1, 0, 0] = 1 := by
  simp [keplerNorm, dotProduct, Fin.sum_univ_three]

private theorem keplerNorm_e3 : keplerNorm ![0, 0, 1] = 1 := by
  simp [keplerNorm, dotProduct, Fin.sum_univ_three]

private theorem circ_isKeplerMotion : IsKeplerMotion 1 1 circR circV where
  ne_zero t h := by
    have := congrFun h 0
    have h1 := congrFun h 1
    simp [circR] at this h1
    have := Real.cos_sq_add_sin_sq t
    simp_all
  hasDerivAt_pos t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [circR, circV] using Real.hasDerivAt_cos t
    · simpa [circR, circV] using Real.hasDerivAt_sin t
    · simpa [circR, circV] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_vel t := by
    rw [keplerNorm_circR, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [circR, circV, keplerNorm_circR] using (Real.hasDerivAt_sin t).fun_neg
    · simpa [circR, circV, keplerNorm_circR] using Real.hasDerivAt_cos t
    · simpa [circR, circV, keplerNorm_circR] using hasDerivAt_const t (0 : ℝ)

private theorem circ_lrl : laplaceRungeLenz 1 1 (circR 0) (circV 0) = 0 := by
  funext i
  fin_cases i <;>
    simp [laplaceRungeLenz, keplerAngularMomentum, circR, circV, cross_apply, keplerNorm_e1]

private theorem circ_angularMomentum_ne : keplerAngularMomentum 1 (circR 0) (circV 0) ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [keplerAngularMomentum, circR, circV, cross_apply] at this

private theorem circ_energy : keplerEnergy 1 1 (circR 0) (circV 0) = -1 / 2 := by
  rw [keplerEnergy, keplerNorm_circR]
  norm_num [circV, dotProduct, Fin.sum_univ_three]

private theorem circ_cross (t : ℝ) : circR t ⨯₃ circV t = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [circR, circV, cross_apply] <;> nlinarith [Real.sin_sq_add_cos_sq t]

private theorem circ_angle (t : ℝ) :
    circR t ⬝ᵥ laplaceRungeLenz 1 1 (circR 0) (circV 0) =
      keplerNorm (circR t) * keplerNorm (laplaceRungeLenz 1 1 (circR 0) (circV 0)) *
        Real.cos t := by
  rw [circ_lrl]; simp [keplerNorm]

private theorem circ_angularSpeed (t : ℝ) :
    HasDerivAt (fun s : ℝ => s)
      (keplerNorm (circR t ⨯₃ circV t) / keplerNorm (circR t) ^ 2) t := by
  rw [circ_cross, keplerNorm_e3, keplerNorm_circR]
  exact (hasDerivAt_id' t).congr_deriv (by norm_num)

/-- Non-vacuity: every hypothesis of `kepler_third_law` holds together on the unit circle with
`θ(t) = t`, `t₀ = 0`, `T = 2π`. -/
example :
    IsKeplerMotion 1 1 circR circV ∧ keplerAngularMomentum 1 (circR 0) (circV 0) ≠ 0 ∧
      keplerEnergy 1 1 (circR 0) (circV 0) < 0 ∧
      (∀ t, circR t ⬝ᵥ laplaceRungeLenz 1 1 (circR 0) (circV 0) =
        keplerNorm (circR t) * keplerNorm (laplaceRungeLenz 1 1 (circR 0) (circV 0)) *
          Real.cos ((fun s : ℝ => s) t)) ∧
      (∀ t, HasDerivAt (fun s : ℝ => s)
        (keplerNorm (circR t ⨯₃ circV t) / keplerNorm (circR t) ^ 2) t) ∧
      (fun s : ℝ => s) (0 + 2 * Real.pi) = (fun s : ℝ => s) 0 + 2 * Real.pi := by
  refine ⟨circ_isKeplerMotion, circ_angularMomentum_ne, ?_, circ_angle, circ_angularSpeed, rfl⟩
  rw [circ_energy]; norm_num

/-- Known answer: `a = -1 / (2 · (-1/2)) = 1`. -/
example : keplerSemiMajorAxis 1 (-1 / 2) = 1 := by
  norm_num [keplerSemiMajorAxis]

/-- Known answer: `a = -1 / (2 · (-7/25)) = 25/14` (the pericentre state of the CM-01 tests). -/
example : keplerSemiMajorAxis 1 (-7 / 25) = 25 / 14 := by
  norm_num [keplerSemiMajorAxis]

/-- The theorem applies on the unit circle: `(2π)² = 4π² · 1 · a³ / 1` with `a = 1`. -/
example : (2 * Real.pi) ^ 2 =
    4 * Real.pi ^ 2 * 1 * keplerSemiMajorAxis 1 (keplerEnergy 1 1 (circR 0) (circV 0)) ^ 3 / 1 :=
  kepler_third_law one_pos one_pos circ_isKeplerMotion circ_angularMomentum_ne
    (by rw [circ_energy]; norm_num) (fun s : ℝ => s) circ_angle circ_angularSpeed 0 (2 * Real.pi)
    rfl

/-- Known answer: at `e = 0` the orbit integral is `∫₀^{2π} 1 dφ = 2π`. -/
example : ∫ φ in (0 : ℝ)..2 * Real.pi, 1 / (1 + 0 * Real.cos φ) ^ 2 = 2 * Real.pi := by
  rw [integral_inv_one_add_mul_cos_sq le_rfl one_pos]
  norm_num

end Coelestis.ClassicalMechanics.Test
