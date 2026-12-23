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
  sorry

end Coelestis.CondensedMatter
