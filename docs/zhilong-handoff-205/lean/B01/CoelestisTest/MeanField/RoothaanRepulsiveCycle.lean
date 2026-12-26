import Coelestis.MeanField.RoothaanRepulsiveCycle

/-! Known Fock values for the repulsive cycle at `U = 1`. Draft author: Claude Opus 5.6. Unbuilt. -/

namespace CoelestisTest.MeanField

open Matrix QM.ManyBody Coelestis.MeanField

/-- Staying on the doubly occupied site costs `2`, moving to the empty site costs `0`. -/
example :
    fockPairing 0 (Matrix.diagonal (onsiteWeight 1)) (doublyOccupied 0) (doublyOccupied 0) = 2 ∧
    fockPairing 0 (Matrix.diagonal (onsiteWeight 1)) (doublyOccupied 0) (doublyOccupied 1) = 0 := by
  rw [(onsite_fockPairing 1 _).1, (onsite_fockPairing 1 _).1]
  constructor <;> norm_num [doublyOccupied, spinOrbitalSite]

/-- The interaction weight is the on-site repulsion and nothing else. -/
example : onsiteWeight 1 (0, 1) = 1 ∧ onsiteWeight 1 (0, 2) = 0 ∧ onsiteWeight 1 (0, 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [onsiteWeight, spinOrbitalSite]

end CoelestisTest.MeanField
