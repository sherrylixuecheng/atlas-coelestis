import Coelestis.ManyBody.JordanWignerOccupationBridge

/-! # Occupation labeling and the fermionic sign for two modes -/

set_option autoImplicit false

namespace CoelestisTest.ManyBody

open Coelestis.ManyBody Fermionic Matrix

/-- The first bit is occupied and the second is empty. -/
private def firstOccupied : FockIndex 2 := fun k => if k = 0 then 1 else 0

example : jordanWignerOccupationEquiv 2 firstOccupied = {0} := by
  decide

example : jordanWignerOccupationEquiv 2 (fun _ => 1) = Finset.univ := by
  decide

/-- Creating at mode 1 with mode 0 already occupied has amplitude -1. -/
example :
    ((2 : ℂ)⁻¹ • (majorana (Sum.inl (1 : Fin 2)) -
      Complex.I • majorana (Sum.inr (1 : Fin 2)))) (fun _ => 1) firstOccupied = -1 := by
  rw [← (jordanWigner_occupation_matrices (1 : Fin 2)).2]
  change QM.ManyBody.cre 1 (jordanWignerOccupationEquiv 2 (fun _ => 1))
    (jordanWignerOccupationEquiv 2 firstOccupied) = -1
  have hInput : jordanWignerOccupationEquiv 2 firstOccupied = {0} := by decide
  have hOutput : jordanWignerOccupationEquiv 2 (fun _ => 1) = insert 1 {0} := by decide
  have hEmpty : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hBelow : QM.ManyBody.below (1 : Fin 2) {0} = 1 := by decide
  rw [hInput, hOutput, QM.ManyBody.cre, if_pos ⟨hEmpty, rfl⟩,
    QM.ManyBody.jwSign, hBelow, pow_one]

end CoelestisTest.ManyBody
