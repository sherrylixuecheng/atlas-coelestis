import Coelestis.StatMech.RotorResponseTruncation

/-! SM-34 · Tests for the edge-Taylor response truncations. -/

set_option autoImplicit false

namespace CoelestisTest.StatMech

open Coelestis.StatMech

/-- Known answer: the first edge-Taylor weight at `n = 2`, `l = 1` is `1/2`. -/
example : PC621Weight.edgeTaylor 2 1 0 = 1 / 2 := by
  norm_num [PC621Weight.edgeTaylor, PC621Weight.leading]

/-- Known answer: at `t = 0` the edge-Taylor convolution for `n = 2`, `l = 0` is `X / 2`,
so its linear coefficient is `1/2`. -/
example : (rotorEdgeConvolution 2 0 0).coeff 1 = 1 / 2 := by
  norm_num [rotorEdgeConvolution, PC621Weight.edgeTaylor, PC621Weight.leading]

/-- Non-vacuity: all hypotheses hold together and the order is strict. -/
example : rotorEdgeResponseTruncation 2 0 2 2 0 < rotorEdgeResponseTruncation 2 0 2 2 1 :=
  rotor_edge_response_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : rotorEdgeResponseTruncation 3 1 3 4 (1 / 2) < rotorEdgeResponseTruncation 3 1 3 4 2 :=
  rotor_edge_response_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end CoelestisTest.StatMech
