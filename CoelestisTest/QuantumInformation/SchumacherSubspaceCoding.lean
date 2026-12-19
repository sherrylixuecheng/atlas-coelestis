import Coelestis.QuantumInformation.SchumacherSubspaceCoding

/-! # A two-symbol source compressed into one retained symbol. -/
set_option autoImplicit false
namespace Coelestis.QuantumInformation

open Matrix

example : (schumacherKeep (κ := Unit) (η := Unit)) () (Sum.inl ()) = 1 := by
  simp [schumacherKeep]

example : (schumacherDrop (κ := Unit) (η := Unit) () ()) () (Sum.inr ()) = 1 := by
  simp [schumacherDrop]

example : schumacherKeep (κ := Unit) (η := Unit) *
    (schumacherKeep (κ := Unit) (η := Unit))ᴴ = 1 :=
  (schumacher_kraus_complete (κ := Unit) (η := Unit) ()).2

end Coelestis.QuantumInformation
