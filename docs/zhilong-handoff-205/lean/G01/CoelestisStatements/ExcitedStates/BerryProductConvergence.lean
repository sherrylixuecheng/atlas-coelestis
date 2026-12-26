import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ES-07 · Convergence of the discrete Berry product

A product of factors of modulus at most one depends on the factors with a telescoping error. For
the two-level latitude loop `(c, s exp (i t))` with `c² + s² = 1` the overlap of neighbouring
points on a uniform grid of `L` points is `c² + s² exp (2πi / L)`. For `L ≥ 7` the `L`-fold
product differs from the continuum factor `exp (2πi s²)` by at most `8π² s² / L`. With two points
and `s² = 1/2` the product vanishes, so a phase read from its argument carries no information:
nonzero links must be assumed.

Proof idea: `|exp(ix) - 1 - ix| ≤ x²` for `|x| ≤ 1`, applied at `x = θ` and `x = s² θ`.
Not covered: general differentiable loops (proved in the accompanying note) and the adiabatic
evolution that realizes the phase.
Catalogue id ES-07.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

/-- Powers of two complex numbers of modulus at most one differ by at most `n` times their
distance. -/
theorem norm_pow_sub_pow_le_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  sorry

/-- One latitude overlap is close to the pure phase of the connection. -/
theorem latitude_link_sub_phase {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I) -
      Complex.exp ((p * θ : ℝ) * Complex.I)‖ ≤ 2 * p * θ ^ 2 := by
  sorry

/-- The discrete latitude product converges to the continuum Berry factor at rate `1 / L`. -/
theorem latitude_berry_product_error {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ℕ} (hL : 7 ≤ L) :
    ‖(((1 - p : ℝ) : ℂ) + p * Complex.exp ((2 * Real.pi / L : ℝ) * Complex.I)) ^ L -
      Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I)‖ ≤ 8 * Real.pi ^ 2 * p / L := by
  sorry

/-- With two grid points on the equator the product vanishes and its argument is the default
value zero, while the continuum factor is `-1`. -/
theorem latitude_two_point_degenerate :
    (((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2 = 0 ∧
    -(((((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2).arg) = 0 ∧
    Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I) = -1 := by
  sorry

end Coelestis.ExcitedStates
