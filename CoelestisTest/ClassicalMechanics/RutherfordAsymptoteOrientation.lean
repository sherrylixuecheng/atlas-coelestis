import Coelestis.ClassicalMechanics.RutherfordAsymptoteOrientation

/-!
# Tests for CM-12.10 and CM-12.11 · Orientation of the repulsive Coulomb asymptotes

Start state `r = (1, 0, 0)`, `v = (0, 2, 0)`, `m = κ = 1` (force constant `k = −1`).

1. **Non-vacuity of the state hypotheses**: `E = 3 > 0` and `L = (0, 0, 2) ≠ 0` at this state.
   No global trajectory witness is given, because that needs ODE existence (as for CM-12.9).
2. **Known answer (asymptotes)**: `A = (5, 0, 0)`, `L × A = (0, 10, 0)`, `e = 5`, so the outgoing
   asymptote is `(1/5, √(24/25), 0)` and the incoming one `(1/5, −√(24/25), 0)`.
3. **Known answer (deflection)**: `−u₋ · u₊ = −(1/25 − 24/25) = 23/25 = 1 − 2/e²`, and the
   deflection angle `π − 2 arccos(1/5)` has cosine `23/25`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM12OrientationTest

open Matrix Real

private noncomputable def startR : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def startV : Fin 3 → ℝ := ![0, 2, 0]

private theorem keplerNorm_e1 : keplerNorm ![1, 0, 0] = 1 := by
  simp [keplerNorm, dotProduct, Fin.sum_univ_three]

private theorem keplerNorm_startR : keplerNorm startR = 1 := keplerNorm_e1

private theorem angularMomentum_start : keplerAngularMomentum 1 startR startV = ![0, 0, 2] := by
  funext i
  fin_cases i <;> simp [keplerAngularMomentum, startR, startV, cross_apply]

private theorem lrl_start : laplaceRungeLenz 1 (-1) startR startV = ![5, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [laplaceRungeLenz, keplerAngularMomentum, startR, startV, cross_apply,
      keplerNorm_e1]

private theorem cross_start : (![0, 0, 2] : Fin 3 → ℝ) ⨯₃ ![5, 0, 0] = ![0, 10, 0] := by
  funext i
  fin_cases i <;> norm_num [cross_apply]

private theorem keplerNorm_five : keplerNorm (![5, 0, 0] : Fin 3 → ℝ) = 5 := by
  have h : (![5, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![5, 0, 0] = 5 ^ 2 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [keplerNorm, h, Real.sqrt_sq (by norm_num)]

private theorem keplerNorm_ten : keplerNorm (![0, 10, 0] : Fin 3 → ℝ) = 10 := by
  have h : (![0, 10, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 10, 0] = 10 ^ 2 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [keplerNorm, h, Real.sqrt_sq (by norm_num)]

/-- Test 1: the energy hypothesis holds at the start state (`E = 3`). -/
example : 0 < keplerEnergy 1 (-1) startR startV := by
  rw [keplerEnergy, keplerNorm_startR]
  norm_num [startV, dotProduct, Fin.sum_univ_three]

/-- Test 1: the angular-momentum hypothesis holds at the start state. -/
example : keplerAngularMomentum 1 startR startV ≠ 0 := by
  rw [angularMomentum_start]
  intro h
  have := congrFun h 2
  simp at this

/-- Test 2: the asymptote directions at the start state are `(1/5, σ √(1 − 1/25), 0)`. -/
private theorem direction_start (σ : ℝ) :
    repulsiveAsymptoteDirection 1 1 startR startV σ = ![1 / 5, σ * √(1 - (1 / 5) ^ 2), 0] := by
  rw [repulsiveAsymptoteDirection, lrl_start, angularMomentum_start, cross_start,
    keplerNorm_five, keplerNorm_ten]
  funext i
  fin_cases i <;> norm_num

example : repulsiveAsymptoteDirection 1 1 startR startV 1 = ![1 / 5, √(1 - (1 / 5) ^ 2), 0] := by
  rw [direction_start, one_mul]

/-- Test 3: `−u₋ · u₊ = 23/25 = 1 − 2/e²` for `e = 5`. -/
example : -(repulsiveAsymptoteDirection 1 1 startR startV (-1) ⬝ᵥ
    repulsiveAsymptoteDirection 1 1 startR startV 1) = 23 / 25 := by
  rw [direction_start, direction_start]
  have hs : √(1 - (1 / 5 : ℝ) ^ 2) * √(1 - (1 / 5) ^ 2) = 1 - (1 / 5) ^ 2 :=
    Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three]
  simp
  nlinarith [hs]

/-- Test 3: the deflection angle for `e = 5` has cosine `23/25`. -/
example : cos (deflectionAngle 5) = 23 / 25 := by
  rw [deflectionAngle, asymptoteAngle, cos_pi_sub, cos_two_mul,
    cos_arccos (by norm_num) (by norm_num)]
  norm_num

end Coelestis.ClassicalMechanics.CM12OrientationTest
