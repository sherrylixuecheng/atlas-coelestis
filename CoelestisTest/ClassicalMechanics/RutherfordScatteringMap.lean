import Coelestis.ClassicalMechanics.RutherfordScatteringMap

/-!
# Tests for CM-12.12 to CM-12.14 · Rutherford scattering from the motion

Start state `r = (1, 0, 0)`, `v = (0, 2, 0)`, `m = κ = 1` (force constant `k = −1`).

1. **Non-vacuity of the state hypotheses**: `E = 3 > 0` and `L = (0, 0, 2) ≠ 0`. No global
   trajectory witness is given, because that needs ODE existence (as for CM-12.9 and CM-12.11).
2. **Known answer (impact parameter)**: `b = |L|/√(2 m E) = 2/√6`.
3. **Known answer (scattering angle)**: `−u₋ · u₊ = 23/25`, so the scattering angle is
   `arccos(23/25)`; with `e = 5`, `tan(θ/2) = 1/√24 = κ/(2Eb) = √6/12`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM12ScatteringMapTest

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
private theorem energy_start : keplerEnergy 1 (-1) startR startV = 3 := by
  rw [keplerEnergy, keplerNorm_startR]
  norm_num [startV, dotProduct, Fin.sum_univ_three]

example : 0 < keplerEnergy 1 (-1) startR startV := by rw [energy_start]; norm_num

/-- Test 1: the angular-momentum hypothesis holds at the start state. -/
example : keplerAngularMomentum 1 startR startV ≠ 0 := by
  rw [angularMomentum_start]
  intro h
  have := congrFun h 2
  simp at this

private theorem keplerNorm_two : keplerNorm (![0, 0, 2] : Fin 3 → ℝ) = 2 := by
  have h : (![0, 0, 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 2] = 2 ^ 2 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [keplerNorm, h, Real.sqrt_sq (by norm_num)]

/-- Test 2: the impact parameter at the start state is `2/√6`. -/
example : repulsiveImpactParameter 1 1 startR startV = 2 / √6 := by
  rw [repulsiveImpactParameter, angularMomentum_start, keplerNorm_two, energy_start]
  norm_num

private theorem direction_start (σ : ℝ) :
    repulsiveAsymptoteDirection 1 1 startR startV σ = ![1 / 5, σ * √(1 - (1 / 5) ^ 2), 0] := by
  rw [repulsiveAsymptoteDirection, lrl_start, angularMomentum_start, cross_start,
    keplerNorm_five, keplerNorm_ten]
  funext i
  fin_cases i <;> norm_num

/-- Test 3: the scattering angle at the start state is `arccos(23/25)`. -/
example : repulsiveScatteringAngle 1 1 startR startV = arccos (23 / 25) := by
  rw [repulsiveScatteringAngle, neg_dotProduct, direction_start, direction_start]
  congr 1
  have hs : √(1 - (1 / 5 : ℝ) ^ 2) * √(1 - (1 / 5) ^ 2) = 1 - (1 / 5) ^ 2 :=
    Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three]
  simp
  nlinarith [hs]

end Coelestis.ClassicalMechanics.CM12ScatteringMapTest
