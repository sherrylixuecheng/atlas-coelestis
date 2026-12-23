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

/-- A three-dimensional source with a two-dimensional retained block (`κ = Fin 2`,
`η = Fin 1`): the Kraus family is complete and the decoder is an isometry. -/
example :
    (schumacherKeep (κ := Fin 2) (η := Fin 1))ᴴ * schumacherKeep (κ := Fin 2) (η := Fin 1) +
      (∑ j : Fin 1, (schumacherDrop (κ := Fin 2) (η := Fin 1) 1 j)ᴴ *
        schumacherDrop (κ := Fin 2) (η := Fin 1) 1 j) = 1 ∧
    schumacherKeep (κ := Fin 2) (η := Fin 1) *
      (schumacherKeep (κ := Fin 2) (η := Fin 1))ᴴ = 1 :=
  schumacher_kraus_complete 1

/-- Known answer: the retained-block projection keeps `inl 1` and kills `inr 0`. -/
example :
    ((schumacherKeep (κ := Fin 2) (η := Fin 1))ᴴ * schumacherKeep (κ := Fin 2) (η := Fin 1))
        (Sum.inl 1) (Sum.inl 1) = 1 ∧
    ((schumacherKeep (κ := Fin 2) (η := Fin 1))ᴴ * schumacherKeep (κ := Fin 2) (η := Fin 1))
        (Sum.inr 0) (Sum.inr 0) = 0 := by
  have h := schumacher_keep_projection (κ := Fin 2) (η := Fin 1)
  constructor
  · exact (congrArg (fun M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ =>
      M (Sum.inl 1) (Sum.inl 1)) h).trans (by simp [schumacherProjection])
  · exact (congrArg (fun M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ =>
      M (Sum.inr 0) (Sum.inr 0)) h).trans (by simp [schumacherProjection])

end Coelestis.QuantumInformation
