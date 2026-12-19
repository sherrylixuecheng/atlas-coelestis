import Coelestis.Plasma.BallisticPhaseMixing

/-! The uniform phase average first vanishes at π, with a bound at unit time. -/

set_option autoImplicit false

namespace Coelestis.Plasma

example : ‖ballisticPhaseAverage 1‖ ≤ 1 := by
  simpa using (ballisticPhaseAverage_eq_sinc_and_bound (r := 1) zero_lt_one).2

example : ballisticPhaseAverage Real.pi = 0 := by
  rw [(ballisticPhaseAverage_eq_sinc_and_bound Real.pi_pos).1,
    Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, Complex.ofReal_zero]

end Coelestis.Plasma
