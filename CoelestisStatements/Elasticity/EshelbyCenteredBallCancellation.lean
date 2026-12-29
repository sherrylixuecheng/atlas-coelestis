import CoelestisStatements.Elasticity.KelvinOffPoleNavier
import LiebThirring.Analysis.FundamentalSolutionIntegrability

/-! # EA-14 · Centered-ball parity cancellations -/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric

namespace Coelestis.Elasticity

/-- Reflection cancels an odd kernel integrated over a centered ball. -/
theorem eshelby_centered_ball_integral_odd (r : ℝ) (f : Position → ℝ) (hf : Function.Odd f) :
    (∫ y in ball (0 : Position) r, f y) = 0 := by
  sorry

/-- The volume potential of a centered ball is even for an even kernel. -/
theorem eshelby_centered_ball_potential_even (r : ℝ) (f : Position → ℝ) (hf : Function.Even f) :
    Function.Even (fun x : Position => ∫ y in ball (0 : Position) r, f (x - y)) := by
  sorry

/-- The first and third coordinate derivatives of an even potential vanish at the center. -/
theorem eshelby_even_potential_odd_partials_center (f : (Fin 3 → ℝ) → ℝ) (hf : Function.Even f)
    (i j k : Fin 3) :
    kelvinPartial f i 0 = 0 ∧
      kelvinPartial (kelvinPartial (kelvinPartial f i) j) k 0 = 0 := by
  sorry

end Coelestis.Elasticity
