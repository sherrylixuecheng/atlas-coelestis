import Mathlib

/-!
# CD-81 · Fermionic hopping sign in the ordered one-hole basis (part of CD-11)

Order the occupied orbitals by site, with either spin orbital permitted
at each occupied site. For a hop from site `j` to the hole `i`, the
annihilation and subsequent creation signs count preceding occupied
orbitals. With no double occupancy these counts are counts of sites.
Multiplying the hole-`i` basis state by `(-1)^i` changes a term
`t c†_i c_j` into a matrix coefficient `-t` on the allowed spin hop.
The statement concerns that coefficient in the projected occupation basis.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Number of occupied sites preceding the annihilated orbital. -/
def oneHoleBeforeRemoval (hole source : ℕ) : ℕ :=
  ((Finset.range source).erase hole).card

/-- Number of occupied sites preceding the created orbital after removal. -/
def oneHoleBeforeInsertion (hole source : ℕ) : ℕ :=
  (((Finset.range hole).erase hole).erase source).card

/-- Moving the electron at `source` to `hole` has a spin-independent
coefficient `-t` after the alternating hole gauge. -/
theorem oneHole_ordered_fock_sign (hole source : ℕ) (h : hole ≠ source) (t : ℝ) :
    ((-1 : ℝ) ^ hole * (-1 : ℝ) ^ source) *
      (((-1 : ℝ) ^ oneHoleBeforeRemoval hole source *
        (-1 : ℝ) ^ oneHoleBeforeInsertion hole source) * t) = -t := by
  have hcount (n k : ℕ) :
      ((Finset.range n).erase k).card = n - (if k < n then 1 else 0) := by
    by_cases hk : k < n
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range, if_pos hk]
    · rw [Finset.erase_eq_of_notMem (fun h => hk (Finset.mem_range.mp h)),
        Finset.card_range, if_neg hk, Nat.sub_zero]
  have hr : oneHoleBeforeRemoval hole source = source - (if hole < source then 1 else 0) :=
    hcount source hole
  have hi : oneHoleBeforeInsertion hole source = hole - (if source < hole then 1 else 0) := by
    unfold oneHoleBeforeInsertion
    rw [Finset.erase_eq_of_notMem (show hole ∉ Finset.range hole by simp)]
    exact hcount hole source
  have hexp :
      (hole + source) + (oneHoleBeforeRemoval hole source + oneHoleBeforeInsertion hole source) =
        2 * (hole + source - 1) + 1 := by
    rw [hr, hi]
    rcases lt_or_gt_of_ne h with hs | hs
    · rw [if_pos hs, if_neg (not_lt_of_ge hs.le)]
      omega
    · rw [if_neg (not_lt_of_ge hs.le), if_pos hs]
      omega
  calc
    _ = (-1 : ℝ) ^
        ((hole + source) + (oneHoleBeforeRemoval hole source + oneHoleBeforeInsertion hole source)) * t := by
      simp only [pow_add]
      ring
    _ = -t := by
      rw [hexp, pow_succ, pow_mul]
      norm_num

end Coelestis.CondensedMatter
