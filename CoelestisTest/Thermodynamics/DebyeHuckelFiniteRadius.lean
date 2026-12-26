import Coelestis.Thermodynamics.DebyeHuckelFiniteRadius

/-! TH-14 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

/-- Non-vacuity: unit ion with `κ = a = ε = 1` has reaction potential `-1/(8 π)`. -/
example : finiteIonPotential 1 1 1 1 1 - 1 / (4 * Real.pi * 1 * 1) = -(1 / (8 * Real.pi)) := by
  rw [finiteIonPotential_reaction one_pos zero_le_one one_pos]
  have hPi := Real.pi_pos.ne'
  field_simp <;> norm_num

/-- Known answer: no screening leaves the bare Coulomb potential. -/
example (Q ε a r : ℝ) : finiteIonPotential Q ε 0 a r = Q / (4 * Real.pi * ε) / r := by
  simp [finiteIonPotential]

/-- Known answer: a 2:1 salt such as calcium chloride has charge factor `2`. -/
example : ((1 : ℝ) * 2 ^ 2 + 2 * (-1) ^ 2) / (1 + 2) = 2 := by
  exact (mean_activity_charge_factor (nuP := 1) (nuM := 2) (zP := 2) (zM := -1)
    (by norm_num) (by norm_num)).trans (by norm_num)

end Coelestis.Thermodynamics
