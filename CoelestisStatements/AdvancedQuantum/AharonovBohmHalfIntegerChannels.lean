import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfFluxRegular

/-!
# QA-11 · Aharonov–Bohm channels of half-integer order `ν = n + 1/2`

At normalized flux `α = 1/2` the channel `m` has cylindrical order `|m − 1/2| = n + 1/2` with
`n = m − 1` (`m ≥ 1`) or `n = −m` (`m ≤ 0`). The radial equation
`−r² f'' − r f' + ν² f = k² r² f` on `r > 0` becomes, for `g = √r f`, the Riccati–Bessel equation
`g'' = (n(n+1)/r² − k²) g`, whose solutions are elementary.

* **Riccati–Bessel functions.** `abRiccatiBessel n x = A_n(1/x) sin(x − nπ/2) + B_n(1/x) cos(x − nπ/2)`
  with polynomials `A_n, B_n` given by the recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'` from
  `S_0 = sin` (DLMF 10.51.2); it is `x j_n(x) = √(πx/2) J_{n+1/2}(x)` (DLMF 10.47.3, 10.49.2).
* **Existence.** `r^{−1/2} S_n(kr)` solves the radial equation of order `n + 1/2` (`k > 0`).
* **Regular solution, unique up to scale.** Every solution on `r > 0` bounded on `(0, 1]` is a real
  multiple of `r^{−1/2} S_n(kr)`. Proof: the lowering operator `(n+1)/r + d/dr` maps order-`n+1`
  solutions to order-`n` ones and the raising operator `(n+1)/r − d/dr` composed with it is `k²`,
  so by induction every solution is `a S_n(kr) + b C_n(kr)` (`C_n` from `C_0 = cos`); `x^n C_n(x)`
  tends to `(2n−1)!! ≠ 0` and `x^n S_n(x)` to `0` at the origin, so boundedness forces `b = 0`.
* **Large-`r` phase.** `√r f(r) = c (e^{−ikr} + R e^{ikr}) + O(1/r)` with
  `R = abHankelRatio (n + 1/2) = e^{−iπ(n+1)}`; the partial-wave character at half flux is
  `R / abHankelRatio |m|`.

Not covered: the free reference channels `J_{|m|}` (integer order, not elementary), so the
denominator `abHankelRatio |m|` is still the standard Hankel phase; boundedness of
`r^{−1/2} S_n(kr)` at the origin for general `n` (checked for `n = 0, 1`); general flux; the
operator domain and the assembled planar amplitude.

Catalogue: QA-11 (generalizes the half-flux channels `m = 0, 1` of round 1 and QA-58).
-/

set_option autoImplicit false

open Filter Set Complex Polynomial
open scoped Topology ContDiff

namespace Coelestis.AdvancedQuantum

/-- `P(1/x) sin(x − θ) + Q(1/x) cos(x − θ)`. -/
noncomputable def abRiccatiForm (P Q : Polynomial ℝ) (θ x : ℝ) : ℝ :=
  P.eval x⁻¹ * Real.sin (x - θ) + Q.eval x⁻¹ * Real.cos (x - θ)

/-- Coefficient polynomials `(A_n, B_n)` of the Riccati–Bessel function `S_n`, from the raising
recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'`. -/
noncomputable def abRiccatiCoeffs : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n + 1 =>
    ((abRiccatiCoeffs n).1 - X ^ 2 * derivative (abRiccatiCoeffs n).2 -
        C ((n : ℝ) + 1) * X * (abRiccatiCoeffs n).2,
      (abRiccatiCoeffs n).2 + C ((n : ℝ) + 1) * X * (abRiccatiCoeffs n).1 +
        X ^ 2 * derivative (abRiccatiCoeffs n).1)

/-- Riccati–Bessel function `S_n(x) = x j_n(x)`, regular solution of
`S'' = (n(n+1)/x² − 1) S`; `S_0 = sin`, `S_1(x) = sin x / x − cos x`. -/
noncomputable def abRiccatiBessel (n : ℕ) (x : ℝ) : ℝ :=
  abRiccatiForm (abRiccatiCoeffs n).1 (abRiccatiCoeffs n).2 ((n : ℝ) * Real.pi / 2) x

/-- **Existence.** `r^{−1/2} S_n(kr)` solves the radial equation of order `n + 1/2` on `r > 0`. -/
theorem abRiccatiBessel_radial (n : ℕ) {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic ((n : ℝ) + 1 / 2)
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r =
      k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  sorry

/-- **Regular half-integer-order radial solutions.** For `ν = n + 1/2` and `k > 0`, every
solution of the radial equation on `r > 0` that is twice differentiable there and bounded on
`(0, 1]` is a real multiple of `r^{−1/2} S_n(kr)`. -/
theorem ab_half_integer_regular_unique (n : ℕ) (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2) f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  sorry

/-- **Half-integer channel phase.** At flux `1/2`, in a channel `m` of order
`|m − 1/2| = n + 1/2` (`m = n + 1` or `m = −n`), every regular radial solution satisfies
`√r f(r) = c (e^{−ikr} + R e^{ikr}) + O(1/r)` as `r → ∞`, with `R` the Hankel ratio of order
`|m − 1/2|`, and the partial-wave character of `AharonovBohmAbelScattering` is `R` divided by
the free Hankel ratio of order `|m|`. -/
theorem ab_half_integer_channel_out_in (n : ℕ) (m : ℤ) (hm : m = (n : ℤ) + 1 ∨ m = -(n : ℤ))
    (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - 1 / 2| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    (∃ c : ℂ, (fun r : ℝ => ((Real.sqrt r * f r : ℝ) : ℂ) -
        c * (Complex.exp (-((k * r : ℝ) : ℂ) * I) +
          abHankelRatio |(m : ℝ) - 1 / 2| * Complex.exp (((k * r : ℝ) : ℂ) * I)))
        =O[atTop] (fun r : ℝ => r⁻¹)) ∧
    abPlanarCharacter (1 / 2) m = abHankelRatio |(m : ℝ) - 1 / 2| / abHankelRatio |(m : ℝ)| := by
  sorry

end Coelestis.AdvancedQuantum
