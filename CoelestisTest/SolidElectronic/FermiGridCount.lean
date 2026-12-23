import Coelestis.SolidElectronic.FermiGridCount

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Matrix QM.Finite

/-- The identity on a two-cell periodic system with one orbital per cell is translation
invariant (and Hermitian). -/
private theorem one_translationInvariant :
    IsTranslationInvariant (1 : Matrix ((Fin 1 → ZMod 2) × Unit) ((Fin 1 → ZMod 2) × Unit) ℂ) := by
  intro a R R' i j
  simp [Matrix.one_apply]

/-- The theorem applied to the nonzero identity Hamiltonian at Fermi level `2`. -/
example : (cfc (fermiStep 2)
      (1 : Matrix ((Fin 1 → ZMod 2) × Unit) ((Fin 1 → ZMod 2) × Unit) ℂ)).trace.re /
      (Fintype.card (Fin 1 → ZMod 2) : ℝ) =
    ∑ j : Unit, ((Finset.univ.filter fun k : Fin 1 → ZMod 2 =>
      (blochBlock_isHermitian one_translationInvariant isHermitian_one (kPoint k)).eigenvalues j
        < 2).card : ℝ) / (Fintype.card (Fin 1 → ZMod 2) : ℝ) :=
  electronDensity_eq_occupiedGridFraction one_translationInvariant isHermitian_one 2

/-- A level at the Fermi energy stays empty and a lower level is filled. -/
example : fermiStep 0 0 = 0 ∧ fermiStep 0 (-1) = 1 := by
  norm_num [fermiStep]

end Coelestis.SolidElectronic
