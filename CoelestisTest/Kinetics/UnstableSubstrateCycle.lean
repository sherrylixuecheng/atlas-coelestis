import Coelestis.Kinetics.UnstableSubstrateCycle

/-! # Tests: KN-16 (extension draft) · An explicit unstable mass-action substrate cycle

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

/-- Known answer: binding, catalysis and hence the flux through step `1` equal one. -/
example : cycleBinding (cycleSteadyS ℝ) (cycleSteadyC ℝ) 1 = 1 := by
  norm_num [cycleBinding, cycleOn, cycleOff, cyclePartner, cycleSteadyS, cycleSteadyC]

/-- Known answer: a uniform substrate shift `u = 1` with fixed complexes binds at rate `4` in step
`0`, so the linearized rate of `S₀` is `−4`. -/
example : cycleSubstrateLinear (fun _ => (1 : ℝ)) (fun _ => 0) 0 = -4 := by
  norm_num [cycleSubstrateLinear, cycleBindingLinear, cycleOn, cycleOff, cyclePartner]

/-- Witness for the quartic lemma: `(z² + 1)(z − 1)(z − 2) = z⁴ − 3z³ + 3z² − 3z + 2`. -/
example : ∃ z : ℂ, 0 < z.re ∧
    z ^ 4 + ((-3 : ℝ) : ℂ) * z ^ 3 + ((3 : ℝ) : ℂ) * z ^ 2
        + ((-3 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ) = 0 :=
  quartic_exists_root_re_pos (-3) 3 (-3) 2 (by norm_num) (by norm_num)

end CoelestisTest.Kinetics
