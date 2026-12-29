import CoelestisStatements.Plasma.PenroseWaterbagMixture

/-!
# Imaginary-axis roots of symmetric multi-band waterbags (PL-13)

For finitely many symmetric two-band waterbags of nonnegative height with
positive inner edges, each individual susceptibility at a positive imaginary
phase speed is below its zero-speed value whenever its height is positive.
Combining the deficit with the previously proved existence implication gives
an exact threshold for imaginary-axis roots. A central band adds a negative
response that can decay faster than the outer-band response. A three-band
example then has two distinct positive imaginary roots despite a negative
zero-speed susceptibility. Here all responses use sums of velocity jumps.
Off-axis roots and a Nyquist criterion for smooth profiles are outside scope.

Catalogue parent: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The sum of the zero-speed susceptibilities is the exact threshold for
purely imaginary growing roots of the specified nonnegative two-band mixture. -/
theorem penrose_waterbag_mixture_imaginary_iff {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B) :
    (∃ η : ℝ, 0 < η ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2) ↔ k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i) := by
  sorry

/-- Complex response of height 1 on [−1,1] and height 4 on [−8,−4] and [4,8]. -/
noncomputable def penroseThreeBandResponse (z : ℂ) : ℂ :=
  (1 / (-(1 : ℂ) - z) - 1 / ((1 : ℂ) - z)) + waterbagDielectricResponse 4 8 4 z

/-- A central band can screen the zero-speed response while allowing two
distinct positive imaginary roots at wavenumber 1/2. -/
theorem penrose_three_band_two_imaginary_roots :
    penroseThreeBandResponse 0 = -1 ∧
      ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ η₁ < 2 ∧ 2 < η₂ ∧ η₂ < 8 ∧
        penroseThreeBandResponse ((η₁ : ℂ) * Complex.I) = (1 / 4 : ℂ) ∧
        penroseThreeBandResponse ((η₂ : ℂ) * Complex.I) = (1 / 4 : ℂ) := by
  sorry

end Coelestis.Plasma
