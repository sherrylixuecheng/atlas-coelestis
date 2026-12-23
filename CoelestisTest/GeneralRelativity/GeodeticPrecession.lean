import Coelestis.GeneralRelativity.GeodeticPrecession

/-!
# Tests for the geodetic precession of a gyroscope on a circular Schwarzschild orbit

* **Known answer at `r = 4M` (`M = 1`, `r = 4`).** `k = √(1 − 3/4) = 1/2`, `ω = √(1/64) = 1/8`
  and the precession angle is `δ = 2π(1 − 1/2) = π`: at four Schwarzschild half-radii the spin
  is reversed after one orbit.
* **Non-vacuity witness.** The explicit field `geodeticSpin 1 4 1 0 0` (spin initially radial)
  is differentiable, Fermi–Walker transported and orthogonal to the four-velocity at `τ = 0`, so
  all hypotheses of `geodetic_spin_rotation` and `geodetic_precession_per_orbit` hold together.
-/

open Lightlike Set Real

noncomputable section

namespace Coelestis.GeneralRelativity.Test.GeodeticPrecessionTests

open Coelestis.GeneralRelativity

/-! ## Known answers at `r = 4M` -/

theorem lapse_one_four : geodeticLapse 1 4 = 1 / 2 := by
  rw [geodeticLapse, show (1 : ℝ) - 3 * 1 / 4 = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem omega_one_four : geodeticOmega 1 4 = 1 / 8 := by
  rw [geodeticOmega, show (1 : ℝ) / 4 ^ 3 = (1 / 8) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem precessionAngle_one_four : geodeticPrecessionAngle 1 4 = π := by
  rw [geodeticPrecessionAngle, lapse_one_four]
  ring

/-- The bound `3πM/r ≤ δ ≤ 3πM/r + 9πM²/r²` is consistent with `δ = π` at `r = 4M`. -/
example : 3 * π * 1 / 4 ≤ π ∧ π ≤ 3 * π * 1 / 4 + 9 * π * 1 ^ 2 / 4 ^ 2 := by
  have := (geodeticPrecessionAngle_bounds (M := 1) (r := 4) one_pos (by norm_num)).2
  rwa [precessionAngle_one_four] at this

/-! ## Non-vacuity witness -/

theorem witness_differentiable (τ : ℝ) (k : Fin 4) :
    DifferentiableAt ℝ (fun s => geodeticSpin 1 4 1 0 0 s k) τ := by
  fin_cases k
  · show DifferentiableAt ℝ (fun s => (4 : ℝ) ^ 3 * geodeticOmega 1 4 / (4 - 2 * 1) *
      (geodeticLapse 1 4 * (0 * cos (geodeticOmega 1 4 * s) - 1 * sin (geodeticOmega 1 4 * s)) /
        (4 - 3 * 1))) τ
    fun_prop
  · show DifferentiableAt ℝ (fun s => 1 * cos (geodeticOmega 1 4 * s) +
      0 * sin (geodeticOmega 1 4 * s)) τ
    fun_prop
  · show DifferentiableAt ℝ (fun _ : ℝ => (0 : ℝ)) τ
    fun_prop
  · show DifferentiableAt ℝ (fun s => geodeticLapse 1 4 *
      (0 * cos (geodeticOmega 1 4 * s) - 1 * sin (geodeticOmega 1 4 * s)) / (4 - 3 * 1)) τ
    fun_prop

theorem witness_orthogonal :
    metricInner (schMetric 1) (circularOrbit 1 4 0) (worldlineVelocity (circularOrbit 1 4) 0)
      (geodeticSpin 1 4 1 0 0 0) = 0 := by
  simp [metricInner, schMetric, Matrix.diagonal_apply, Fin.sum_univ_four, geodeticSpin,
    worldlineVelocity, circularOrbit]

/-- All hypotheses of the rotation theorem hold together; it gives the rotated spin. -/
example (τ : ℝ) := geodetic_spin_rotation (M := 1) (r := 4) one_pos (by norm_num)
  witness_differentiable
  (geodeticSpin_isFermiWalkerTransported (M := 1) (r := 4) one_pos (by norm_num) 1 0 0)
  witness_orthogonal τ

/-- The same witness satisfies the per-orbit theorem's hypotheses. -/
example := geodetic_precession_per_orbit (M := 1) (r := 4) one_pos (by norm_num)
  witness_differentiable
  (geodeticSpin_isFermiWalkerTransported (M := 1) (r := 4) one_pos (by norm_num) 1 0 0)
  witness_orthogonal

/-- At `r = 4M` an initially radial spin (`spinRadial = s₀`, `spinAzimuthal = 0`) is reversed
after one orbit. -/
example : spinRadial 1 4 (geodeticSpin 1 4 1 0 0 (geodeticOrbitalPeriod 1 4)) =
    -spinRadial 1 4 (geodeticSpin 1 4 1 0 0 0) := by
  have hT := geodeticSpin_isFermiWalkerTransported (M := 1) (r := 4) one_pos (by norm_num) 1 0 0
  obtain ⟨h1, -⟩ := geodetic_precession_per_orbit (M := 1) (r := 4) one_pos (by norm_num)
    witness_differentiable hT witness_orthogonal
  have hAz : spinAzimuthal 1 4 (geodeticSpin 1 4 1 0 0 0) = 0 := by
    simp [spinAzimuthal, geodeticSpin]
  rw [h1, hAz, precessionAngle_one_four, Real.cos_pi]
  ring

end Coelestis.GeneralRelativity.Test.GeodeticPrecessionTests
