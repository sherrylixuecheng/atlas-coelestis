import Coelestis.StatMech.RotorResponseTruncation

/-! # A two-term truncation exhibits strict response at p=2. -/
namespace CoelestisTest.StatMech

open Coelestis.StatMech

example : rotorResponseTruncation 2 0 2 2 0 < rotorResponseTruncation 2 0 2 2 1 :=
  rotor_response_strict (by decide) (by decide) (by decide) (by decide) (by decide)

example : rotorResponseTruncation 2 0 2 0 1 = 0 := by simp [rotorResponseTruncation]

end CoelestisTest.StatMech
