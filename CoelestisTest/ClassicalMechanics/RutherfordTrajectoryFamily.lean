import Coelestis.ClassicalMechanics.RutherfordTrajectoryFamily

/-!
# Tests for CM-12.15 to CM-12.17 · the family of repulsive Coulomb trajectories

1. **Non-vacuity of CM-12.9–CM-12.14.** With `m = κ = E = b = 1`, CM-12.15 gives a global solution
   of `m r̈ = κ r/|r|³` whose energy is positive and whose angular momentum is nonzero, so the
   hypotheses of CM-12.9–CM-12.14 hold together for an actual trajectory (the earlier test file
   could only check them at a state).
2. **Known answer (Rutherford, right-angle scattering).** With `m = κ = 1` and `E = 1/2`,
   `tan(θ/2) = κ/(2Eb)` gives `b = 1` at `θ = π/2`: `impactParameter 1 (1/2) (π/2) = cot(π/4) = 1`.
   CM-12.17 then gives a trajectory with `E = 1/2` scattered through `π/2` with impact parameter
   `1`, and every trajectory with `E = 1/2`, `L ≠ 0` scattered through `π/2` has impact
   parameter `1`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM12TrajectoryFamilyTest

open Real

/-- Test 1: a global trajectory satisfying every hypothesis of CM-12.9–CM-12.14. -/
example : ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion 1 (-1) r v ∧
    0 < keplerEnergy 1 (-1) (r 0) (v 0) ∧ keplerAngularMomentum 1 (r 0) (v 0) ≠ 0 := by
  obtain ⟨r, v, hK, hE, hL, -⟩ :=
    repulsive_kepler_exists (m := 1) (κ := 1) (E := 1) (b := 1) one_pos one_pos one_pos one_pos
  exact ⟨r, v, hK, by rw [hE]; exact one_pos, hL⟩

/-- Test 2 (known answer of the definition): `(κ/2E) cot(θ/2) = cot(π/4) = 1`. -/
private theorem impactParameter_right_angle : impactParameter 1 (1 / 2) (π / 2) = 1 := by
  have h : (√2 / 2 : ℝ) ≠ 0 := by positivity
  rw [impactParameter, show π / 2 / 2 = π / 4 by ring, cot_eq_cos_div_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, div_self h]
  norm_num

/-- Test 2: a trajectory with `E = 1/2` is scattered through `π/2` with impact parameter `1`. -/
example : ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion 1 (-1) r v ∧
    keplerEnergy 1 (-1) (r 0) (v 0) = 1 / 2 ∧ repulsiveScatteringAngle 1 1 (r 0) (v 0) = π / 2 ∧
    repulsiveImpactParameter 1 1 (r 0) (v 0) = 1 := by
  obtain ⟨⟨r, v, hK, hE, hθ, hb⟩, -, -⟩ :=
    repulsive_impactParameter_of_angle (m := 1) (κ := 1) (E := 1 / 2) (θ := π / 2) one_pos one_pos
      (by norm_num) (by positivity) (by linarith [Real.pi_pos])
  exact ⟨r, v, hK, hE, hθ, hb.trans impactParameter_right_angle⟩

/-- Test 2: every trajectory with `E = 1/2` and `L ≠ 0` scattered through `π/2` has `b = 1`. -/
example (r v : ℝ → Fin 3 → ℝ) (hK : IsKeplerMotion 1 (-1) r v)
    (hE : keplerEnergy 1 (-1) (r 0) (v 0) = 1 / 2) (hL : keplerAngularMomentum 1 (r 0) (v 0) ≠ 0)
    (hθ : repulsiveScatteringAngle 1 1 (r 0) (v 0) = π / 2) :
    repulsiveImpactParameter 1 1 (r 0) (v 0) = 1 :=
  ((repulsive_impactParameter_of_angle (m := 1) (κ := 1) (E := 1 / 2) (θ := π / 2) one_pos
    one_pos (by norm_num) (by positivity) (by linarith [Real.pi_pos])).2.1 r v hK hE hL hθ).trans
    impactParameter_right_angle

end Coelestis.ClassicalMechanics.CM12TrajectoryFamilyTest
