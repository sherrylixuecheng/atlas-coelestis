import Coelestis.CondensedMatter.SSHOverlapNonzero

/-!
# Tests for the SSH overlap criterion (CD-15)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

open QM.Finite

/-- Four grid points, intercell hopping larger: the phase is `π` with no further hypothesis. -/
example : (discreteBerryPhase (sshFrame 1 2 : ZMod 4 → _) : Real.Angle) =
    (Real.pi : Real.Angle) := by
  rw [ssh_berryPhase_of_four_le one_pos two_pos (by norm_num) 2 le_rfl rfl,
    if_neg (by norm_num)]

/-- Four grid points, intracell hopping larger: the phase is zero. -/
example : (discreteBerryPhase (sshFrame 2 1 : ZMod 4 → _) : Real.Angle) = 0 := by
  rw [ssh_berryPhase_of_four_le two_pos one_pos (by norm_num) 2 le_rfl rfl,
    if_pos (by norm_num)]

/-- Known answer at `m = 2`, `j = 0`: the weighted sines give the first weight. -/
example (r s : ℝ) : r * Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / (2 : ℕ)) +
    s * Real.sin (Real.pi * ((0 : ℕ) : ℝ) / (2 : ℕ)) = r := by
  simp

end Coelestis.CondensedMatter.Test
