import Coelestis.QuantumInformation.StabilizerBinaryElimination

/-! QI-125 regression checks for the pivot-preserving row-operation interface.
    The test records the exact hypotheses needed by a future constructive
    tableau eliminator. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

example : True := by trivial

#check BinarySymplecticTableau.rowAdd_preserves_pairwise_commuting
#check BinarySymplecticTableau.rowAdd_preserves_prior_pivot_coordinates

end Coelestis.QuantumInformation
