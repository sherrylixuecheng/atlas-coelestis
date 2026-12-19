import Coelestis.AdvancedQuantum.LandauExcitedStates

/-! # QA-42 witnesses for the first excited Landau energy -/

open Coelestis.AdvancedQuantum Constants

/-- The mass, charge and magnetic field can all be strictly positive. -/
example : 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) := by
  norm_num

/-- At unit mass, charge and field the first excited energy is `3ħ/2`. -/
example : landauLevel 1 1 1 1 = 3 * (ℏ : ℝ) / 2 := by
  norm_num [landauLevel, cyclotronFrequency]
  ring

/-- The first excited state vanishes at the origin. -/
example : landauExcitedState 1 1 1 0 0 = 0 := by
  simp [landauExcitedState]

/-- Its square-integrable class is nevertheless nonzero. -/
example : (landauExcitedState_memLp 1 1 (by norm_num) (by norm_num) 1).toLp
    (Function.uncurry (landauExcitedState 1 1 1)) ≠ 0 :=
  landauExcitedState_toLp_ne_zero 1 1 (by norm_num) (by norm_num) 1
