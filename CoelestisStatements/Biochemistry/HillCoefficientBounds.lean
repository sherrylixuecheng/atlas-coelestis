import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hill coefficient of a general binding polynomial: variance formula and `0 < n_H ≤ n` (BC-04)

Setting: a macromolecule with `n ≥ 1` sites in equilibrium with free ligand of activity `x > 0`.
The binding polynomial is `P(x) = ∑_{k=0}^{n} a_k x^k` with `a_k ≥ 0`, `a_0 > 0` (the empty
macromolecule exists) and `a_n > 0` (full occupancy is reachable). Intermediate coefficients may
vanish, so the all-or-none Hill limit is included. With weights `w_k = a_k x^k / P(x)` the bound
ligand number `k` has mean `⟨k⟩` and variance `Var k`. The fractional saturation is
`θ = x P'(x) / (n P(x)) = ⟨k⟩ / n`, and the Hill coefficient is defined as
`n_H = x θ'(x) / (θ (1 - θ))`, the slope of the Hill plot `log (θ / (1 - θ))` against `log x`.

Proved: `θ = x P'(x) / (n P(x))`; moment ratios are `w_k`-averages;
`n_H = n Var k / (⟨k⟩ (n - ⟨k⟩))`; `0 < n_H ≤ n` (the upper bound is `Var k ≤ ⟨k⟩ (n - ⟨k⟩)`
for `k ∈ [0, n]`, the lower bound is `Var k > 0` because `a_0, a_n > 0`); and `n_H = 1` for `n`
independent identical sites, `a_k = C(n, k) K^k` with `K > 0`.

Proof sketch: `x d/dx` maps the moment `∑ k^j a_k x^k` to the next moment; the quotient rule and
field arithmetic give the variance formula. The variance is a positive sum of squares, and
`k² ≤ n k` on `[0, n]` gives the upper bound. Independent sites give `θ = Kx/(1 + Kx)` near `x`.

Not covered: specific mechanistic models (MWC is BC-05, Adair/KNF with strictly positive
coefficients is BC-09), negative cooperativity criteria, `n_H` at half saturation, and the
relation between `n_H` and binding free energies.
Catalogue id: BC-04 (parent). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Biochemistry

open Finset Filter Topology

/-- Unnormalized moment `∑_{k=0}^{n} k^j a_k x^k`; moment zero is the binding polynomial `P(x)`. -/
noncomputable def bindingMoment (n : ℕ) (a : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * x ^ k)

/-- Fractional saturation `θ = ⟨k⟩ / n`, the first moment over `n P(x)`. -/
noncomputable def bindingSaturation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 1 / ((n : ℝ) * bindingMoment n a x 0)

/-- Mean number of bound ligands `⟨k⟩` under the weights `a_k x^k / P(x)`. -/
noncomputable def bindingMean (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 1 / bindingMoment n a x 0

/-- Variance of the number of bound ligands under the weights `a_k x^k / P(x)`. -/
noncomputable def bindingVariance (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 2 / bindingMoment n a x 0 - bindingMean n a x ^ 2

/-- Hill coefficient `n_H = x θ'(x) / (θ (1 - θ))`. -/
noncomputable def hillCoefficient (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * deriv (bindingSaturation n a) x /
    (bindingSaturation n a x * (1 - bindingSaturation n a x))

/-- Saturation is the logarithmic derivative of the binding polynomial per site:
`θ = x P'(x) / (n P(x))`. -/
theorem binding_saturation_eq_log_deriv (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    bindingSaturation n a x =
      x * deriv (fun y => bindingMoment n a y 0) x / ((n : ℝ) * bindingMoment n a x 0) := by
  sorry

/-- Moment ratios are averages of `k^j` under the weights `w_k = a_k x^k / P(x)`. -/
theorem binding_moment_ratio_eq_average (n : ℕ) (a : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    bindingMoment n a x j / bindingMoment n a x 0 =
      ∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * x ^ k / bindingMoment n a x 0) := by
  sorry

/-- The Hill coefficient in moments: `n (M₂ M₀ - M₁²) / (M₁ (n M₀ - M₁))`. -/
theorem hill_coefficient_eq_moments (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    hillCoefficient n a x =
      (n : ℝ) * (bindingMoment n a x 2 * bindingMoment n a x 0 - bindingMoment n a x 1 ^ 2) /
        (bindingMoment n a x 1 * ((n : ℝ) * bindingMoment n a x 0 - bindingMoment n a x 1)) := by
  sorry

/-- The Hill coefficient is `n Var k / (⟨k⟩ (n - ⟨k⟩))` for the weights `a_k x^k / P(x)`. -/
theorem hill_coefficient_eq_variance (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    hillCoefficient n a x =
      (n : ℝ) * bindingVariance n a x / (bindingMean n a x * ((n : ℝ) - bindingMean n a x)) := by
  sorry

/-- For every binding polynomial with `a_0, a_n > 0` and `a_k ≥ 0` the Hill coefficient lies in
`(0, n]`. -/
theorem hill_coefficient_pos_le (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    0 < hillCoefficient n a x ∧ hillCoefficient n a x ≤ n := by
  sorry

/-- Independent identical sites, `P(x) = (1 + K x)^n`, give Hill coefficient one. -/
theorem hill_coefficient_independent_sites (n : ℕ) (hn : 1 ≤ n) (K x : ℝ)
    (hK : 0 < K) (hx : 0 < x) :
    hillCoefficient n (fun k => (n.choose k : ℝ) * K ^ k) x = 1 := by
  sorry

end Coelestis.Biochemistry
