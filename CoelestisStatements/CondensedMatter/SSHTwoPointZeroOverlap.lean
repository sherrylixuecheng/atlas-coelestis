import QM.Finite.Topology.SSH

/-!
# Vanishing overlap on a two-point SSH grid (CD-15)

Use the occupied SSH frame of `QM.Finite.ssh_berryPhase` on `ZMod 2`, with intracell hopping
`1` and intercell hopping `2`. The two Bloch hoppings are `3` and `-1`, so the normalized
lower-band vectors are orthogonal. The cyclic overlap product therefore vanishes.

This witnesses the need for the nonvanishing-link hypothesis in the finite-grid theorem.
At zero product the library's total argument function gives zero, while the phase of the
overlap product is undefined. The continuum Zak holonomy is outside this statement.

Catalogue id: CD-15. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open QM.Finite

/-- The first link of the two-point SSH occupied frame is zero. -/
theorem ssh_twoPoint_overlap_zero :
    overlapLink (sshFrame 1 2 : ZMod 2 → _) 1 0 = 0 := by
  sorry

/-- The total argument at the zero overlap product does not give the intercell-branch value. -/
theorem ssh_twoPoint_discreteBerryPhase_ne_pi :
    (discreteBerryPhase (sshFrame 1 2 : ZMod 2 → _) : Real.Angle) ≠
      (Real.pi : Real.Angle) := by
  sorry

end Coelestis.CondensedMatter
