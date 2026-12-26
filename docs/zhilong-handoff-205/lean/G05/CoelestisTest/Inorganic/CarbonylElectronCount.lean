import Coelestis.Inorganic.CarbonylElectronCount

/-! Tests for IC-08: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- Chromium (group 6) needs six CO, iron (group 8) five, nickel (group 10) four. -/
example : neutralLXCount 6 0 6 0 = 18 ∧ neutralLXCount 8 0 5 0 = 18 ∧
    neutralLXCount 10 0 4 0 = 18 := by
  norm_num [neutralLXCount]

/-- Manganese (group 7) has no neutral mononuclear carbonyl with eighteen electrons. -/
example : ¬ ∃ l : ℕ, neutralLXCount 7 0 l 0 = 18 := by
  rw [neutral_carbonyl_eighteen_iff]
  decide

end Coelestis.Inorganic
