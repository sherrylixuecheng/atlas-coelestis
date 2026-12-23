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

private theorem squareCut_card :
    (peierlsCut squareBonds centerEndpoint exteriorEndpoint centerRegion).card = 4 := by
  simp [peierlsCut, peierlsInside, squareBonds, centerEndpoint, exteriorEndpoint, centerRegion]

example (K : ℝ) :
    peierlsWeight squareBonds centerEndpoint exteriorEndpoint K (fun _ => false) =
      Real.exp (-8 * K) := by
  simp [peierlsWeight, peierlsDisagreementCount, peierlsSpin, squareBonds, centerEndpoint,
    exteriorEndpoint]
  ring

/-- The Peierls bound applied to the single flipped site: the probability that
all four boundary bonds disagree is at most `exp(-8K)`. -/
example (K : ℝ) :
    peierlsCutProbability squareBonds centerEndpoint exteriorEndpoint K centerRegion ≤
      Real.exp (-8 * K) := by
  refine (peierlsCutProbability_le squareBonds centerEndpoint exteriorEndpoint K
    centerRegion).trans_eq ?_
  rw [squareCut_card]
  congr 1
  push_cast
  ring

end Coelestis.CriticalPhenomena
