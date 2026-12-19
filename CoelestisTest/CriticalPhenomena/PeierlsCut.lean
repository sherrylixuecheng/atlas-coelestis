import Coelestis.CriticalPhenomena.PeierlsCut

/-!
# Checks for the finite Peierls bound

A single free site on the square lattice has four bonds to the exterior. With
plus boundary spins, assigning minus to that site makes all four bonds disagree.
-/

set_option autoImplicit false

open scoped Classical

namespace Coelestis.CriticalPhenomena

private def squareBonds : Finset (Fin 4) := Finset.univ
private def centerEndpoint (_ : Fin 4) : Option Unit := some ()
private def exteriorEndpoint (_ : Fin 4) : Option Unit := none
private def centerRegion : Finset Unit := {()}

example : peierlsDisagrees
    (peierlsCut squareBonds centerEndpoint exteriorEndpoint centerRegion)
    centerEndpoint exteriorEndpoint (fun _ => false) := by
  simp [peierlsDisagrees, peierlsSpin, centerEndpoint, exteriorEndpoint]

example :
    (peierlsCut squareBonds centerEndpoint exteriorEndpoint centerRegion).card = 4 := by
  simp [peierlsCut, peierlsInside, squareBonds, centerEndpoint, exteriorEndpoint, centerRegion]

example (K : ℝ) :
    peierlsWeight squareBonds centerEndpoint exteriorEndpoint K (fun _ => false) =
      Real.exp (-8 * K) := by
  simp [peierlsWeight, peierlsDisagreementCount, peierlsSpin, squareBonds, centerEndpoint,
    exteriorEndpoint]
  ring

end Coelestis.CriticalPhenomena
