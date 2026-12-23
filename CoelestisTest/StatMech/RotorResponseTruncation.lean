import Coelestis.StatMech.RotorResponseTruncation

/-! # A two-term truncation exhibits strict response at p=2. -/
namespace CoelestisTest.StatMech

open Coelestis.StatMech

example : rotorResponseTruncation 2 0 2 2 0 < rotorResponseTruncation 2 0 2 2 1 :=
  rotor_response_strict (by decide) (by decide) (by decide) (by decide) (by decide)

example : rotorResponseTruncation 2 0 2 0 1 = 0 := by simp [rotorResponseTruncation]

/-- Strict response away from the threshold data: `n = 3`, `l = 1`, `p = 3`, four terms, and
arguments `1/2 < 2`. -/
example : rotorResponseTruncation 3 1 3 4 (1 / 2) < rotorResponseTruncation 3 1 3 4 2 :=
  rotor_response_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CoelestisTest.StatMech
