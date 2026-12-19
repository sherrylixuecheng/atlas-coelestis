import ComparatorChallenges.CoulsonRushbrooke

/-!
# CG-100 (CG-04 statement) · Coulson–Rushbrooke pairing

For the finite real Hückel matrix of an alternant hydrocarbon, the two diagonal
blocks vanish and the coupling blocks are transposes. The energy reference sets
the common on-site term to zero. The reflection sign of the characteristic
polynomial is fixed by the total number of orbitals. Changing the sign of the
coordinates on one sublattice pairs the eigenspaces at opposite energies.
-/

namespace Coelestis.ChemicalGraph

/-- Characteristic-polynomial reflection and pairing of eigenvalues in the alternant model. -/
theorem coulsonRushbrooke : ComparatorChallenges.CoulsonRushbrooke.AlternantPairing := by
  sorry

end Coelestis.ChemicalGraph
