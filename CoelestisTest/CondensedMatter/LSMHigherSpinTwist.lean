import Coelestis.CondensedMatter.LSMHigherSpinTwist

/-! CD-09 · Two spin-3/2 sites in the zero magnetization sector. -/

open Coelestis.CondensedMatter

private def zeroMagnetization : LSMHigherSpinConfig 1 3 := ![0, 3]

example : lsmSpinTwistExponent zeroMagnetization = 3 := by
  decide

example : lsmSpinTwistExponent (lsmSpinShift zeroMagnetization) = 0 := by
  decide

example :
    lsmSpinTwistRoot 2 ^ lsmSpinTwistExponent (lsmSpinShift zeroMagnetization) =
      -(lsmSpinTwistRoot 2 ^ lsmSpinTwistExponent zeroMagnetization) :=
  lsm_higher_spin_twist_sign (show Odd (3 : ℕ) from ⟨1, by decide⟩) zeroMagnetization (by decide)
