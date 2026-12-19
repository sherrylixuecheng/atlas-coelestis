import Coelestis.SolidElectronic.FermiGridCount

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Matrix QM.Finite

/-- The assumptions admit a two-cell periodic system with one orbital per cell. -/
example :
    ∃ H : Matrix ((Fin 1 → ZMod 2) × Unit) ((Fin 1 → ZMod 2) × Unit) ℂ,
      IsTranslationInvariant H ∧ H.IsHermitian :=
  ⟨0, fun _ _ _ _ _ => rfl, Matrix.isHermitian_zero⟩

/-- A level at the Fermi energy stays empty and a lower level is filled. -/
example : fermiStep 0 0 = 0 ∧ fermiStep 0 (-1) = 1 := by
  norm_num [fermiStep]

end Coelestis.SolidElectronic
