import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# NE-37 · Biased continuous-time walk thermodynamic uncertainty relation

For a positive observation time and positive forward/backward rates with nonzero drift,
the one-current thermodynamic uncertainty inequality follows from the first term of the
log-ratio expansion at `x = (a − b)/(a + b)`. The homogeneous biased walk has mean current
`T(a − b)`, variance `T(a + b)`, and mean entropy production `T(a − b) log(a/b)`.
The theorem takes these moment and entropy formulas as the model inputs. It does not
construct a stochastic process or cover general Markov jump networks.
-/

namespace Coelestis.Nonequilibrium

set_option autoImplicit false

theorem biasedWalkUncertainty {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hT : 0 < T) :
    (T * (a + b)) / (T * (a - b)) ^ 2 ≥
      2 / (T * (a - b) * Real.log (a / b)) := by
  sorry

end Coelestis.Nonequilibrium
