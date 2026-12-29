import Coelestis.CondensedMatter.SSHTwoPointZeroOverlap

/-! Non-vacuity and an endpoint check for the two-point SSH example (CD-15). -/

set_option autoImplicit false

open Matrix QM.Finite

example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) ≠ 2 ∧ (2 : ℕ) = 1 + 1 := by
  norm_num

example (k : ZMod 2) :
    (sshFrame 1 2 k)ᴴ * sshFrame 1 2 k = 1 ∧
      sshHamiltonian 1 2 k * sshFrame 1 2 k = (-(‖sshHopping 1 2 k‖ : ℂ)) • sshFrame 1 2 k :=
  sshFrame_lowerBand (by norm_num) (by norm_num) (by norm_num) k

example : sshHopping 1 2 (0 : ZMod 2) = 3 := by
  norm_num [sshHopping]
