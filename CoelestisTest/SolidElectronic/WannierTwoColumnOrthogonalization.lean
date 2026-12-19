import Coelestis.SolidElectronic.WannierTwoColumnOrthogonalization

/-! # BS-16 · The shear of an orthonormal pair is removed -/

open Coelestis.SolidElectronic
open scoped Matrix

example (z : Fin 2 → ℂ) :
    wannierGramResidual (fun _ => ![1, 0]) (fun _ => ![1, 1]) z = ![0, 1] := by
  funext i
  fin_cases i <;> simp [wannierGramResidual, wannierGramPair, Fin.sum_univ_two]
