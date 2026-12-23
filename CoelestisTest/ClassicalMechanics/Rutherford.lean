import Coelestis.ClassicalMechanics.Rutherford

/-!
# Tests for CM-12 · Rutherford scattering cross section

1. **The hypotheses can hold together**: `k = E = b = 1` satisfies the hypotheses of the deflection
   theorems, `θ = π/2` with `k = E = 1` those of the cross-section theorem, and `p = 1`, `e = 2` those
   of the asymptote theorem.
2. **Known answer (asymptote)**: a hyperbola of eccentricity `e = 2` has asymptotes at
   `φ∞ = arccos(1/2) = π/3` and so deflects by `θ = π − 2π/3 = π/3`.
3. **Known answer (impact parameter)**: right-angle scattering `θ = π/2` happens at `b = k/(2E)`
   (`cot(π/4) = 1`), half the distance of closest approach `k/E` in a head-on collision.
4. **Known answer (cross section)**: with `k = 4`, `E = 1`, `dσ/dΩ(π/2) = 1/sin⁴(π/4) = 4`.
5. **Known answer (eccentricity)**: `m = 2`, `v = 1`, `b = 1`, `k = 1` give `E = 1`, `L = 2`, and
   `e = √(1 + 2·1·4/2) = √5 = √(1 + (2·1·1/1)²)`.
-/

namespace Coelestis.ClassicalMechanics.Test

open Real

/-- Test 1: the hypotheses of the deflection, cross-section and asymptote theorems are satisfiable. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < π / 2 ∧ π / 2 < π := ⟨one_pos, by positivity, by linarith [pi_pos]⟩

example : tan (deflectionAngle (√(1 + (2 * 1 * 1 / 1) ^ 2)) / 2) = 1 / (2 * 1 * 1) :=
  (tan_half_deflectionAngle 1 1 1 one_pos one_pos one_pos).2.2

/-- Test 2: `e = 2` gives asymptotes at `π/3` and deflection `π/3`. -/
private theorem asymptoteAngle_two : asymptoteAngle 2 = π / 3 := by
  rw [asymptoteAngle, show (1 : ℝ) / 2 = cos (π / 3) by rw [cos_pi_div_three]]
  exact arccos_cos (by positivity) (by linarith [pi_pos])

private theorem deflectionAngle_two : deflectionAngle 2 = π / 3 := by
  rw [deflectionAngle, asymptoteAngle_two]; ring

example : Filter.Tendsto (repulsiveOrbitRadius 1 2) (nhdsWithin (π / 3) (Set.Iio (π / 3)))
    Filter.atTop := by
  have h := (repulsiveOrbit_asymptote 1 2 one_pos one_lt_two).2
  rwa [asymptoteAngle_two] at h

/-- Test 3: right-angle scattering at `b = k/(2E)`. -/
private theorem impactParameter_pi_div_two (k E : ℝ) : impactParameter k E (π / 2) = k / (2 * E) := by
  rw [impactParameter, show π / 2 / 2 = π / 4 by ring, cot_eq_cos_div_sin, cos_pi_div_four,
    sin_pi_div_four, div_self (by positivity), mul_one]

/-- Test 4: `k = 4`, `E = 1`, `θ = π/2` gives `dσ/dΩ = 4`. -/
private theorem crossSection_pi_div_two : differentialCrossSection (impactParameter 4 1) (π / 2) = 4 := by
  rw [rutherford_crossSection 4 1 (π / 2) (by norm_num) one_pos (by positivity)
    (by linarith [pi_pos]), show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]
  have h2 : (√2 / 2) ^ 4 = 1 / 4 := by
    rw [div_pow, show (√2) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h2]; norm_num

/-- Test 5: eccentricity for `m = 2`, `v = 1`, `b = 1`, `k = 1` is `√5`. -/
example : coulombEccentricity 2 1 (2 * 1 ^ 2 / 2) (2 * 1 * 1) = √5 := by
  rw [coulombEccentricity_of_impactParameter 2 1 1 1 two_pos one_ne_zero]; norm_num

end Coelestis.ClassicalMechanics.Test
