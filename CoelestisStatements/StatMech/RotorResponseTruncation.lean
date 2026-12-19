import Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SM-34 · Strict ordering of truncated rotor response series

For dimension at least two, imported coefficient positivity implies
monotonicity of every finite response sum with nonnegative argument.
At power p≥2 a truncation that includes the coefficient at t=p−1
is strictly increasing: that term has both positive coefficient and
positive exponent. Identification with the physical infinite expansion
and interchanging its limits remain outside this theorem.
-/
namespace Coelestis.StatMech

open Finset PC621Identity

/-- Truncate the series of coefficients of degree p in the rotor convolution. -/
noncomputable def rotorResponseTruncation (n l p T : ℕ) (x : ℚ) : ℚ :=
  ∑ t ∈ range T, (convolution (2 * l + n + 2 * t - 2) l t).coeff p * x ^ t

/-- Truncations containing the positive witness term strictly order any
nonnegative increasing response arguments. -/
theorem rotor_response_strict {n l p T : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (hT : p - 1 < T) {x y : ℚ} (hx : 0 ≤ x) (hxy : x < y) :
    rotorResponseTruncation n l p T x < rotorResponseTruncation n l p T y := by
  sorry

end Coelestis.StatMech
