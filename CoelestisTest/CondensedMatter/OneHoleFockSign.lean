import Coelestis.CondensedMatter.OneHoleFockSign

open Coelestis.CondensedMatter

example : oneHoleBeforeRemoval 1 4 = 3 ∧ oneHoleBeforeInsertion 1 4 = 1 := by decide

example : oneHoleBeforeRemoval 4 1 = 1 ∧ oneHoleBeforeInsertion 4 1 = 3 := by decide

example :
    ((-1 : ℝ) ^ 2 * (-1 : ℝ) ^ 4) *
      (((-1 : ℝ) ^ oneHoleBeforeRemoval 2 4 *
        (-1 : ℝ) ^ oneHoleBeforeInsertion 2 4) * 7) = -7 :=
  oneHole_ordered_fock_sign 2 4 (by decide) 7
