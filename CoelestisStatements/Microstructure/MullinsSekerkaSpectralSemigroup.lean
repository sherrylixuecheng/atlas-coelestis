import SphericalHarmonics.L2Decomposition
import CoelestisStatements.Microstructure.MullinsSekerkaHarmonicFlowSector

/-!
# MK-12 · Bounded forward spectral evolution at fixed radius

For the one-sided linearized growth law of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, positive
capillarity bounds the growth exponents above uniformly in the
harmonic degree. We use an elementary quadratic majorant and the
orthogonal Hilbert decomposition of the actual sphere sectors.
For each nonnegative time the exponential multipliers act on the
square-summable sector coefficients, giving bounded linear maps
on the entire sphere `L²`. Their composition adds time, and the
restriction to every shape sector is the physical mode multiplier.

Degrees zero and one are fixed in this extension of the shape
evolution to ambient `L²`. The result is a frozen-radius forward
linear evolution. The sector decomposition comes from Apache-2.0
`gleason-theorem-lean`, pinned to upstream commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped NNReal

namespace Coelestis.Microstructure

/-- A nonnegative uniform upper bound on the growth exponents. -/
noncomputable def mullinsSekerkaSpectralBound (Δ Γ R M : ℝ) : ℝ :=
  (M / R ^ 3) * ((Δ * R) ^ 2 / (4 * Γ))

/-- The shape exponent, extended by zero on degrees zero and one. -/
noncomputable def mullinsSekerkaSpectralRate (Δ Γ R M : ℝ) (degree : ℕ) : ℝ :=
  if 2 ≤ degree then mullinsSekerkaModeGrowth (degree - 1) Δ Γ R M else 0

/-- Positive capillarity bounds the growth exponent of every degree
above by the same finite constant. -/
theorem mullinsSekerka_spectral_growth_upper_bound (m : ℕ) (Δ Γ R M : ℝ)
    (hΓ : 0 < Γ) (hR : 0 < R) (hM : 0 ≤ M) :
    mullinsSekerkaModeGrowth m Δ Γ R M ≤ mullinsSekerkaSpectralBound Δ Γ R M := by
  sorry

/-- The actual fixed-radius sector multipliers define bounded linear
forward evolution on the sphere's Hilbert sum. -/
theorem mullinsSekerka_forward_spectral_semigroup (Δ Γ R M : ℝ)
    (hΓ : 0 < Γ) (hR : 0 < R) (hM : 0 ≤ M) :
    let J := sectorL2_isHilbertSum.linearIsometryEquiv
    ∃ T : ℝ≥0 → L2S2 →L[ℝ] L2S2,
      T 0 = ContinuousLinearMap.id ℝ L2S2 ∧
      (∀ s t, T (s + t) = (T s).comp (T t)) ∧
      (∀ t, ‖T t‖ ≤ Real.exp ((t : ℝ) * mullinsSekerkaSpectralBound Δ Γ R M)) ∧
      (∀ t x degree, J (T t x) degree =
        Real.exp ((t : ℝ) * mullinsSekerkaSpectralRate Δ Γ R M degree) • J x degree) ∧
      (∀ (t : ℝ≥0) (m : ℕ), 0 < m → ∀ u : sectorL2 (m + 1),
        T t (u : L2S2) = Real.exp ((t : ℝ) * mullinsSekerkaModeGrowth m Δ Γ R M) • (u : L2S2)) := by
  sorry

end Coelestis.Microstructure
