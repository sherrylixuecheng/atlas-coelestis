import Coelestis.GeneralRelativity.LovelockLinearizedCoefficient

set_option autoImplicit false

open Coelestis.GeneralRelativity

example : lovelockConformalDivergence 1 (-1 / 2) (fun _ _ _ => 1) 0 = 0 := by
  norm_num [lovelockConformalDivergence, Fin.sum_univ_four]

/-- Known answer: the Ricci term alone (`a = 1`, `b = 0`) is not divergence-free on the
constant symmetric jet; its divergence component is `-2·4 - 4 = -12`. -/
example : lovelockConformalDivergence 1 0 (fun _ _ _ => 1) 0 = -12 := by
  norm_num [lovelockConformalDivergence, Fin.sum_univ_four]

/-- Non-vacuity: the Einstein combination `a = 2`, `b = -1` is divergence-free on every
totally symmetric conformal jet, so the hypothesis holds and the theorem returns the
ratio `b = -a/2`. -/
example : (-1 : ℝ) = -2 / 2 :=
  lovelock_linearized_einstein_ratio 2 (-1) (by
    intro T hT
    have h1 : T 1 1 0 = T 0 1 1 := by rw [(hT 1 1 0).2, (hT 1 0 1).1]
    have h2 : T 2 2 0 = T 0 2 2 := by rw [(hT 2 2 0).2, (hT 2 0 2).1]
    have h3 : T 3 3 0 = T 0 3 3 := by rw [(hT 3 3 0).2, (hT 3 0 3).1]
    norm_num [lovelockConformalDivergence, Fin.sum_univ_four, h1, h2, h3] <;> ring)
