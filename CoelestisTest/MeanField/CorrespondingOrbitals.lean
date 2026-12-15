import Coelestis.MeanField.CorrespondingOrbitals

/-! Checks for identical occupied spaces and zero-rank overlap in MF-13. -/

namespace CoelestisTest.MeanField

open Coelestis.MeanField

private def occupied : Submodule ℂ ℂ := ⊤

private def occupiedOrbital : occupied := ⟨1, Submodule.mem_top⟩

example : ‖occupiedOrbital‖ = 1 ∧
    orbitalOverlap occupied occupied occupiedOrbital = occupiedOrbital := by
  constructor
  · change ‖(1 : ℂ)‖ = 1
    exact norm_one
  · exact occupied.orthogonalProjectionOnto_mem_subspace_eq_self occupiedOrbital

example : (orbitalOverlap ⊥ occupied).singularValues 0 = 0 := by
  have h : orbitalOverlap ⊥ occupied = 0 := by
    simp [orbitalOverlap, Submodule.orthogonalProjectionOnto_bot]
  simp [h]

end CoelestisTest.MeanField
