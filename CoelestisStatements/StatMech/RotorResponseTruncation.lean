import Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Weight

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

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `CoelestisStatements.StatMech.RotorEdgeResponseScale`. -/
section

/-!
# SM-34 · Rotor response truncations on the edge-Taylor scale

Setting. Dimension `n ≥ 2`, harmonic degree `l`, coefficient degree `p ≥ 2` and a
finite truncation `T` containing the total index `t = p − 1`. The upstream rotor
library (SM-29) defines the edge Taylor coefficients `edgeTaylor n l k` by the edge-series
recurrence, and shows (SM-29.3, `PC621Weight.physical_weight`) that on each diagonal
`t` the edge products `edgeTaylor n (l+1) k · edgeTaylor n l (t−k)` are one common
positive multiple `c_t` of the generalized-binomial products in the signed convolution
`PC621Identity.convolution`.

Here the signed convolution is rebuilt from the edge Taylor products themselves
(`rotorEdgeConvolution`), so that its coefficients carry the recurrence normalization.

Results.
* `rotor_edge_convolution_scale`: on each diagonal the edge-Taylor convolution is
  `C c_t` times the generalized-binomial convolution, with `c_t > 0`.
* `rotor_edge_response_strict`: the finite response sums built from the edge-Taylor
  convolution coefficients are strictly increasing in a nonnegative argument, exactly as
  SM-34.1 states for the unscaled coefficients.

Proof sketch: the scale theorem is SM-29.3 termwise; coefficients scale by `c_t > 0`, so
the nonnegativity and the strict positivity at `t = p − 1` of SM-29.1 carry over.

Not covered: identification of the edge Taylor coefficients with the physical rotor
covariance coefficients (spherical-harmonic eigenvalues), the infinite series, its
convergence and the interchange of limits, and the two-edge-cut Gibbs covariance inequality.

Catalogue id: SM-34 (proposed proposition). Written by Claude Opus 5.5 medium; builds on
the SM-34 module by GPT-6.2 Sol medium and on the vendored RotorBondCovariance library.
-/

set_option autoImplicit false

namespace Coelestis.StatMech

open Finset PC621Identity

/-- The rotor signed convolution with edge Taylor products as weights. -/
noncomputable def rotorEdgeConvolution (n l t : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (t + 1),
    Polynomial.C (PC621Weight.edgeTaylor n (l + 1) k * PC621Weight.edgeTaylor n l (t - k)) *
      ((1 + Polynomial.X) ^ (l + 1 + 2 * k) - (1 + Polynomial.X) ^ (l + 2 * (t - k)))

/-- Truncated response series of the degree-`p` edge-Taylor coefficients. -/
noncomputable def rotorEdgeResponseTruncation (n l p T : ℕ) (x : ℚ) : ℚ :=
  ∑ t ∈ range T, (rotorEdgeConvolution n l t).coeff p * x ^ t

/-- On each diagonal the edge-Taylor convolution is a positive multiple of the
generalized-binomial signed convolution. -/
theorem rotor_edge_convolution_scale (n l t : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℚ, 0 < c ∧
      rotorEdgeConvolution n l t = Polynomial.C c * convolution (2 * l + n + 2 * t - 2) l t := by
  sorry

/-- Edge-Taylor response truncations containing the positive witness term strictly order
nonnegative increasing arguments. -/
theorem rotor_edge_response_strict {n l p T : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (hT : p - 1 < T) {x y : ℚ} (hx : 0 ≤ x) (hxy : x < y) :
    rotorEdgeResponseTruncation n l p T x < rotorEdgeResponseTruncation n l p T y := by
  sorry

end Coelestis.StatMech

end
