import Coelestis.SolidElectronic.BlochTimeReversalMultiplicity

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open CondensedMatter.Crystal

/-- The zero Bloch Hamiltonian with one spin has a nontrivial fixed-fiber doublet. -/
example :
    Even (Module.finrank ℂ (Module.End.eigenspace
      (Matrix.toEuclideanLin ((0 : Matrix (Unit × Finset (Fin 1)) (Unit × Finset (Fin 1)) ℂ))) 0)) := by
  let T := (QM.Finite.spinTimeReversal Unit 1).toLinearMap
  have hsq : ∀ x, T (T x) = -x := by
    intro x
    change QM.Finite.spinTimeReversal Unit 1 (QM.Finite.spinTimeReversal Unit 1 x) = -x
    rw [QM.Finite.spinTimeReversal_sq]
    simp
  have h := bloch_time_reversal_fixed_character
    (fun _ : BrillouinZone ℤ => (0 : Matrix (Unit × Finset (Fin 1)) (Unit × Finset (Fin 1)) ℂ))
    1 T hsq Matrix.isHermitian_zero (by intro x; simp) 0
  exact h.2 (by simp)

/-- The zero Hamiltonian has the entire spin space as its zero eigenspace. -/
example : Module.End.eigenspace
    (Matrix.toEuclideanLin (0 : Matrix (Unit × Finset (Fin 1)) (Unit × Finset (Fin 1)) ℂ)) 0 = ⊤ := by
  simp

end Coelestis.SolidElectronic
