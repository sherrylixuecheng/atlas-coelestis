import Coelestis.Electrochemistry.MHCDensityOfStates

/-! Tests for EC-09: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- At zero overpotential the two rates agree for every density of states. -/
example (ρ : ℝ → ℝ) : mhcReductionDOS ρ 1 0 = mhcOxidationDOS ρ 1 0 := by
  rw [mhcDOS_detailed_balance ρ one_pos, Real.exp_zero, one_mul]

/-- The counterexample density has the same reduction rate at every overpotential. -/
example (η : ℝ) : mhcReductionDOS (fun x => 1 + Real.exp x) 1 η =
    mhcReductionDOS (fun x => 1 + Real.exp x) 1 0 := by
  rw [mhcReductionDOS_one_add_exp one_pos, mhcReductionDOS_one_add_exp one_pos]

/-- Its rate is not zero, so the refutation does not rest on a divergent integral. -/
example : 0 < mhcReductionDOS (fun x => 1 + Real.exp x) 1 0 := by
  rw [mhcReductionDOS_one_add_exp one_pos]
  have := Real.pi_pos
  exact Real.sqrt_pos.mpr (by positivity)

end Coelestis.Electrochemistry
