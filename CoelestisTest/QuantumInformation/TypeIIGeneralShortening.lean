import Mathlib.Tactic.NormNum
import Coelestis.QuantumInformation.TypeIIGeneralShortening

open Coelestis.QuantumInformation

open QecCert

example (H : Fin (1 * (4 - 0)) → SympVec (Fp 2) 4)
    (hcode : IsStabilizerCode (Fp 2) (Fp 2) 4 0 2 H) (hType : IsTypeIIBinary H) :
    ∃ H' : Fin (1 * (3 - 1)) → SympVec (Fp 2) 3,
      IsPureStabilizerCode (Fp 2) (Fp 2) 3 1 1 H' ∧ IsTypeIIBinary H' :=
  typeII_shortening_at (n := 3) (d := 2) (by norm_num) 0 H hcode hType
