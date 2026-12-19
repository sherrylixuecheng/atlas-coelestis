import Coelestis.ManyBody.JordanWignerDirac

/-! # The vacuum column is annihilated on the single-mode bit basis. -/
namespace CoelestisTest.ManyBody

open Fermionic Matrix Coelestis.ManyBody

example (u : FockIndex 1) :
    ((2 : ℂ)⁻¹ • (majorana (Sum.inl 0) + Complex.I • majorana (Sum.inr 0)) : Matrix (FockIndex 1) (FockIndex 1) ℂ) u (fun _ ↦ 0) = 0 := by
  simpa using (jordanWigner_dirac_entries (n := 1) 0 u (fun _ ↦ 0)).1

example : (0 : FockIndex 1) 0 = 0 := rfl

end CoelestisTest.ManyBody
