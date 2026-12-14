import Coelestis.ClassicalMechanics.Kepler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CM-01 · Tests for the Kepler problem

**Non-vacuity.** With `m = k = 1`, the unit circular orbit `r(t) = (cos t, sin t, 0)`,
`v(t) = (-sin t, cos t, 0)` satisfies `IsKeplerMotion` (it never hits the centre, `ṙ = v`,
`v̇ = -r = -(k / (m |r|³)) r`), has nonzero angular momentum, and satisfies the angle hypothesis
of the conic theorems for every `θ` (its Laplace–Runge–Lenz vector is `0`). So every hypothesis
of `kepler_orbit_polar` and `kepler_eccentricity_lt_one_iff` holds together.

**Known answers.** On the circle: `L = (0, 0, 1)`, `A = 0`, `E = -1/2`. At the pericentre state
`r = (1, 0, 0)`, `v = (0, 6/5, 0)` with `m = k = 1`: `L = (0, 0, 6/5)`, `A = (11/25, 0, 0)`
(pointing to the pericentre, `e = 0.44`), `E = -7/25`, and `|A|² = 1 + 2 E |L|²`
(`0.1936 = 1 - 0.8064`).
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix

private noncomputable def circR (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]
private noncomputable def circV (t : ℝ) : Fin 3 → ℝ := ![-Real.sin t, Real.cos t, 0]

private theorem keplerNorm_circR (t : ℝ) : keplerNorm (circR t) = 1 := by
  simp [keplerNorm, circR, dotProduct, Fin.sum_univ_three, ← sq, Real.cos_sq_add_sin_sq]

private theorem keplerNorm_e1 : keplerNorm ![1, 0, 0] = 1 := by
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

/-- The circular orbit: angular momentum `(0, 0, 1)`. -/
example : keplerAngularMomentum 1 (circR 0) (circV 0) = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [keplerAngularMomentum, circR, circV, cross_apply]

/-- The circular orbit: the Laplace–Runge–Lenz vector vanishes (eccentricity `0`). -/
example : laplaceRungeLenz 1 1 (circR 0) (circV 0) = 0 := by
  funext i
  fin_cases i <;>
    simp [laplaceRungeLenz, keplerAngularMomentum, circR, circV, cross_apply, keplerNorm_e1]

/-- The circular orbit: energy `-1/2`. -/
example : keplerEnergy 1 1 (circR 0) (circV 0) = -1 / 2 := by
  rw [keplerEnergy, keplerNorm_circR]
  norm_num [circV, dotProduct, Fin.sum_univ_three]

/-- Non-vacuity: all hypotheses of the polar orbit equation hold together (any `θ`). -/
example (t θ : ℝ) :
    IsKeplerMotion 1 1 circR circV ∧ keplerAngularMomentum 1 (circR 0) (circV 0) ≠ 0 ∧
      circR t ⬝ᵥ laplaceRungeLenz 1 1 (circR 0) (circV 0) =
        keplerNorm (circR t) * keplerNorm (laplaceRungeLenz 1 1 (circR 0) (circV 0)) *
          Real.cos θ := by
  have hA : laplaceRungeLenz 1 1 (circR 0) (circV 0) = 0 := by
    funext i
    fin_cases i <;>
      simp [laplaceRungeLenz, keplerAngularMomentum, circR, circV, cross_apply, keplerNorm_e1]
  refine ⟨circ_isKeplerMotion, ?_, ?_⟩
  · intro h
    have := congrFun h 2
    simp [keplerAngularMomentum, circR, circV, cross_apply] at this
  · rw [hA]; simp [keplerNorm]

/-- The theorems apply: the circular orbit has radius `1 = (|L|²/(mk)) / (1 + 0 · cos θ)`. -/
example (t θ : ℝ) : keplerNorm (circR t) =
    (keplerNorm (keplerAngularMomentum 1 (circR 0) (circV 0)) ^ 2 / (1 * 1)) /
      (1 + keplerNorm (laplaceRungeLenz 1 1 (circR 0) (circV 0)) / (1 * 1) * Real.cos θ) := by
  have hA : laplaceRungeLenz 1 1 (circR 0) (circV 0) = 0 := by
    funext i
    fin_cases i <;>
      simp [laplaceRungeLenz, keplerAngularMomentum, circR, circV, cross_apply, keplerNorm_e1]
  refine (kepler_orbit_polar one_pos one_pos circ_isKeplerMotion ?_ t θ ?_).2
  · intro h
    have := congrFun h 2
    simp [keplerAngularMomentum, circR, circV, cross_apply] at this
  · rw [hA]; simp [keplerNorm]

private def periR : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def periV : Fin 3 → ℝ := ![0, 6 / 5, 0]

private theorem keplerNorm_periR : keplerNorm periR = 1 := keplerNorm_e1

/-- Known answer: `L = (0, 0, 6/5)` at the pericentre state. -/
example : keplerAngularMomentum 1 periR periV = ![0, 0, 6 / 5] := by
  funext i
  fin_cases i <;> simp [keplerAngularMomentum, periR, periV, cross_apply]

/-- Known answer: `A = (11/25, 0, 0)`, pointing to the pericentre (`e = 11/25`). -/
example : laplaceRungeLenz 1 1 periR periV = ![11 / 25, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [laplaceRungeLenz, keplerAngularMomentum, periR, periV, cross_apply, keplerNorm_e1]

/-- Known answer: `E = 1/2 · 36/25 - 1 = -7/25`. -/
example : keplerEnergy 1 1 periR periV = -7 / 25 := by
  rw [keplerEnergy, keplerNorm_periR]
  norm_num [periV, dotProduct, Fin.sum_univ_three]

/-- Known answer consistent with `|A|² = (mk)² + 2 m E |L|²`: `(11/25)² = 1 - 2 · 7/25 · 36/25`. -/
example : ((11 : ℝ) / 25) ^ 2 = 1 + 2 * 1 * (-7 / 25) * (6 / 5) ^ 2 := by norm_num

end Coelestis.ClassicalMechanics.Test
