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

/-!
## Step 7 tests: repulsive Coulomb orbit from the state

State `r = (1, 0, 0)`, `v = (0, 2, 0)`, `m = κ = 1` (force constant `k = −1`).
Known answers: `L = (0, 0, 2)`, `A = (5, 0, 0)`, `E = 3`, so `e = 5 = √(1 + 2·3·4)` and the
pericentre distance `p/(e − 1) = 4/4 = 1`.
Non-vacuity: the hypotheses of `repulsive_orbit_of_state` hold at `φ = 0`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM12Test

open Matrix

private noncomputable def startR : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def startV : Fin 3 → ℝ := ![0, 2, 0]

private theorem keplerNorm_e1 : keplerNorm ![1, 0, 0] = 1 := by
  simp [keplerNorm, dotProduct, Fin.sum_univ_three]

private theorem keplerNorm_startR : keplerNorm startR = 1 := keplerNorm_e1

private theorem angularMomentum_start : keplerAngularMomentum 1 startR startV = ![0, 0, 2] := by
  funext i
  fin_cases i <;> simp [keplerAngularMomentum, startR, startV, cross_apply]

/-- Known answer: `A = p × L − m k r̂ = (4, 0, 0) + (1, 0, 0)`. -/
private theorem lrl_start : laplaceRungeLenz 1 (-1) startR startV = ![5, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [laplaceRungeLenz, keplerAngularMomentum, startR, startV, cross_apply,
      keplerNorm_e1]

private theorem keplerNorm_five : keplerNorm (![5, 0, 0] : Fin 3 → ℝ) = 5 := by
  have h : (![5, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![5, 0, 0] = 25 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [keplerNorm, h, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem keplerNorm_two : keplerNorm (![0, 0, 2] : Fin 3 → ℝ) = 2 := by
  have h : (![0, 0, 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 2] = 4 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [keplerNorm, h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Known answer: the pericentre distance of `p = 4`, `e = 5` is `1`. -/
example : repulsiveOrbitRadius 4 5 0 = 1 := by
  norm_num [repulsiveOrbitRadius]

/-- Known answer: `e = √(1 + 2 E L²/(m κ²)) = √25 = 5` for `E = 3`, `L = 2`. -/
example : coulombEccentricity 1 1 3 2 = 5 := by
  rw [coulombEccentricity, show (1 + 2 * 3 * 2 ^ 2 / (1 * 1 ^ 2) : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Non-vacuity: every hypothesis of `repulsive_orbit_of_state` holds at the start state. -/
example : keplerNorm startR = repulsiveOrbitRadius
    (keplerNorm (keplerAngularMomentum 1 startR startV) ^ 2 / (1 * 1))
    (keplerNorm (laplaceRungeLenz 1 (-1) startR startV) / (1 * 1)) 0 := by
  have hx : startR ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [startR] at this
  have hL : keplerAngularMomentum 1 startR startV ≠ 0 := by
    rw [angularMomentum_start]
    intro h
    have := congrFun h 2
    simp at this
  have hφ : startR ⬝ᵥ laplaceRungeLenz 1 (-1) startR startV =
      keplerNorm startR * keplerNorm (laplaceRungeLenz 1 (-1) startR startV) * Real.cos 0 := by
    rw [lrl_start, keplerNorm_startR, keplerNorm_five, Real.cos_zero]
    norm_num [startR, dotProduct, Fin.sum_univ_three]
  exact (repulsive_orbit_of_state (m := 1) (κ := 1) one_pos one_pos startR startV hx hL 0 hφ).2

end Coelestis.ClassicalMechanics.CM12Test

/-! ## CM-12.9 tests: escape and asymptote cone

Start state `r = (1, 0, 0)`, `v = (0, 2, 0)`, `m = κ = 1`. Non-vacuity of the energy hypothesis:
`E = 3 > 0` at this state. Known answer: the limiting cosine `m κ/|A|` is `1/5 = 1/e`
(`A = (5, 0, 0)`, `e = 5`). No global trajectory witness is given, because that needs ODE
existence.
-/

namespace Coelestis.ClassicalMechanics.CM12EscapeTest

open Matrix

private noncomputable def startR : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def startV : Fin 3 → ℝ := ![0, 2, 0]

private theorem keplerNorm_startR : keplerNorm startR = 1 := by
  simp [keplerNorm, startR, dotProduct, Fin.sum_univ_three]

/-- The energy hypothesis of CM-12.9 holds at the start state: `E = 3`. -/
example : 0 < keplerEnergy 1 (-1) startR startV := by
  rw [keplerEnergy, keplerNorm_startR]
  norm_num [startV, dotProduct, Fin.sum_univ_three]

/-- Known answer: the limiting cosine `m κ/|A|` equals `1/e = 1/5`. -/
example : (1 * 1 : ℝ) / keplerNorm (laplaceRungeLenz 1 (-1) startR startV) = 1 / 5 := by
  have hN1 : keplerNorm (![1, 0, 0] : Fin 3 → ℝ) = 1 := keplerNorm_startR
  have hA : laplaceRungeLenz 1 (-1) startR startV = ![5, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [laplaceRungeLenz, keplerAngularMomentum, hN1, startR, startV,
        cross_apply] <;> norm_num
  rw [hA]
  have : keplerNorm (![5, 0, 0] : Fin 3 → ℝ) = 5 := by
    rw [keplerNorm, show (![5, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![5, 0, 0] = 5 ^ 2 by
      simp [dotProduct, Fin.sum_univ_three]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  norm_num

end Coelestis.ClassicalMechanics.CM12EscapeTest
