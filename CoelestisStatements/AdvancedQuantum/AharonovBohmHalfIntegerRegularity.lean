import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfIntegerChannels

/-!
# QA-11 · Regularity of the half-integer-order Aharonov–Bohm profile

At normalized flux `α = 1/2` every channel has order `ν = n + 1/2`; the Riccati–Bessel function
`S_n = abRiccatiBessel n` (`x j_n(x)`) gives the candidate regular profile `r^{−1/2} S_n(kr)`.

* **Bound at the origin.** `|S_n(x)| ≤ x^{n+1}` for every `x > 0` (DLMF 10.52.1 gives the
  leading term `j_n(z) ∼ z^n/(2n+1)!!`; the bound keeps the order and drops the constant).
* **Existence and uniqueness.** For `k > 0` the profile is twice differentiable on `r > 0`,
  solves the radial equation of order `n + 1/2`, is bounded on `(0, 1]` and is not identically
  zero; every solution with these properties is a real multiple of it.

Not covered: general flux, the free reference channels `J_{|m|}`, the operator domain and the
assembled planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- **Bound at the origin.** `|S_n(x)| ≤ x^{n+1}` for every `x > 0`. -/
theorem abs_abRiccatiBessel_le (n : ℕ) : ∀ {x : ℝ}, 0 < x →
    |abRiccatiBessel n x| ≤ x ^ (n + 1) := by
  sorry

/-- **Regular solution of every half-integer channel: existence and uniqueness.** For
`ν = n + 1/2` and `k > 0`, the profile `φ(r) = r^{−1/2} S_n(kr)` is twice differentiable on
`r > 0`, solves the radial equation, is bounded on `(0, 1]` and is not identically zero; every
solution with these properties is a real multiple of `φ`. -/
theorem ab_half_integer_regular_exists_unique (n : ℕ) (k : ℝ) (hk : 0 < k) :
    ((∀ r, 0 < r → DifferentiableAt ℝ
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ
        (deriv (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x))) r) ∧
      (∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2)
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r =
          k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r))) ∧
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)| ≤ C) ∧
      (∃ r, 0 < r ∧ r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r) ≠ 0)) ∧
    ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2) f r = k ^ 2 * r ^ 2 * f r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) →
      ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  sorry

end Coelestis.AdvancedQuantum
