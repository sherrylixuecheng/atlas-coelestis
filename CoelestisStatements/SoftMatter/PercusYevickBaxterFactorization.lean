import CoelestisStatements.SoftMatter.PercusYevickBaxterCore

/-!
# PS-21 · Baxter's Wiener–Hopf factorization of the Percus–Yevick hard-sphere direct correlation

Setting: three-dimensional hard spheres of unit diameter at packing fraction `η < 1`, number density
`ρ = 6η/π`, so `2πρ = 12η`. The Wertheim–Thiele direct correlation function `c` is the cubic
`percusYevickCore η` inside the core and zero outside. For a radial function supported in the unit ball
the three-dimensional Fourier transform is `ĉ(k) = (4π/k) ∫₀¹ r c(r) sin(kr) dr` (`k ≠ 0`); this radial
form is the definition used here (`percusYevickDirectTransform`).

Version: the factorization identity of Baxter (1968), in the form recalled by Coquand–Sperl
(arXiv:1912.06574, eqs. (1)–(3), (6), (7)): with the Baxter factor `Q(r) = a(r² − 1)/2 + b(r − 1)` on
`[0, 1]` (zero outside) and `Q̂(k) = 1 − 2πρ ∫₀¹ e^{ikr} Q(r) dr`,

  `1 − ρ ĉ(k) = Q̂(k) Q̂(−k)` for every real `k ≠ 0`,

where `a`, `b` solve Baxter's two moment equations (PS-72). Since `S(k) = 1/(1 − ρĉ(k))`, this is the
statement `S(k) = (Q̂(k) Q̂(−k))⁻¹`.

Proof sketch: `a`, `b` are explicit (`percusYevick_baxter_coefficients`). All integrals are polynomials
times `sin`/`cos` on `[0, 1]` with explicit antiderivatives. The identity is then polynomial in
`sin k`, `cos k`, `1/k`, `η` and `1/(1 − η)`, modulo `sin² + cos² = 1`.

Not covered: the derivation of the factorization from the Ornstein–Zernike equation and the
Percus–Yevick closure (existence of the Wiener–Hopf factor, Baxter's `h`-equation), and the virial
route.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

/-- Radial form of the three-dimensional Fourier transform of the Wertheim–Thiele direct correlation,
supported on the unit core. -/
noncomputable def percusYevickDirectTransform (η k : ℝ) : ℝ :=
  4 * Real.pi / k * ∫ r in (0 : ℝ)..1, r * percusYevickCore η r * Real.sin (k * r)

/-- Baxter's Wiener–Hopf factor `Q̂(k) = 1 − 12η ∫₀¹ e^{ikr} Q(r) dr` at unit diameter. -/
noncomputable def percusYevickBaxterTransform (η a b k : ℝ) : ℂ :=
  1 - 12 * η * ∫ r in (0 : ℝ)..1,
    Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (percusYevickBaxterFactor a b r : ℂ)

/-- Cosine moment of the Baxter factor. -/
theorem percusYevick_baxter_cos_integral (a b k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r) =
      (a + b) * Real.cos k / k ^ 2 - a * Real.sin k / k ^ 3 - b / k ^ 2 := by
  sorry

/-- Sine moment of the Baxter factor. -/
theorem percusYevick_baxter_sin_integral (a b k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, Real.sin (k * r) * percusYevickBaxterFactor a b r) =
      (a + b) * Real.sin k / k ^ 2 + a * Real.cos k / k ^ 3 - a / k ^ 3 - a / (2 * k) - b / k := by
  sorry

/-- Sine moment of `r c(r)` for the Wertheim–Thiele core. -/
theorem percusYevick_core_sin_integral (η k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, r * percusYevickCore η r * Real.sin (k * r)) =
      (-((1 + 2 * η) ^ 2 / (1 - η) ^ 4) / k ^ 2 + 2 * (6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4) / k ^ 2 - η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4) * (4 / k ^ 2 - 24 / k ^ 4)) * Real.sin k +
        ((1 + 2 * η) ^ 2 / (1 - η) ^ 4 / k + 6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4 * (-1 / k + 2 / k ^ 3) -
          η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4) * (-1 / k + 12 / k ^ 3 - 24 / k ^ 5)) * Real.cos k -
        (2 * (6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4) / k ^ 3 + 24 * (η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4)) / k ^ 5) := by
  sorry

/-- The Baxter transform in terms of the cosine and sine moments of the factor. -/
theorem percusYevick_baxter_transform_eq (η a b k : ℝ) :
    percusYevickBaxterTransform η a b k =
      ((1 - 12 * η * ∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) -
        Complex.I * ((12 * η * ∫ r in (0 : ℝ)..1,
          Real.sin (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) := by
  sorry

/-- **Baxter factorization.** For the Percus–Yevick hard-sphere solution, `1 − ρĉ(k) = Q̂(k) Q̂(−k)`
for every real `k ≠ 0`, with `ρ = 6η/π` and `a`, `b` fixed by Baxter's moment equations. -/
theorem percusYevick_baxter_factorization (η a b k : ℝ) (hη : η < 1) (hk : k ≠ 0)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    ((1 - 6 * η / Real.pi * percusYevickDirectTransform η k : ℝ) : ℂ) =
      percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k) := by
  sorry

end Coelestis.SoftMatter
