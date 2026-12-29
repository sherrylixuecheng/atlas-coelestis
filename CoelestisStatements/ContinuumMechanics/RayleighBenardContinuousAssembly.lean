import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# FL-20 · Horizontal Plancherel trajectories for continuous frequencies

Horizontal Hilbert-valued Fourier transform followed by the vertical
circle's Fourier basis gives a mixed Plancherel isometry. In the
vertical-constant transverse sector the horizontal derivative
multiplier uses the angular wavenumber `2πξ` for Mathlib's Fourier
convention. The scalar spectral heat evolution therefore gives an
actual strongly continuous physical horizontal `L²` trajectory with
the specified initial data. The Fourier-space evolution identity is
asserted at every nonnegative time. Tonelli and the sequence norm identity
also identify positive-mode product data with horizontal Hilbert-valued data,
so the coupled multiplier gives actual trajectories on that coefficient space.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped ENNReal Matrix NNReal Topology lp

namespace Coelestis.ContinuumMechanics

/-- Put three scalar spectral coordinates in longitudinal, thermal and
transverse order. -/
def rayleighPositivePack (x : Fin 3 → ℂ) : RayleighContinuousFibre :=
  (![x 0, x 1], x 2)

/-- Read the longitudinal, thermal and transverse coordinates. -/
def rayleighPositiveUnpack (x : RayleighContinuousFibre) : Fin 3 → ℂ :=
  ![x.1 0, x.1 1, x.2]


/-- Horizontal (L²) heat evolution of arbitrary physical data for the
vertical-constant transverse amplitude, reconstructed by Plancherel. -/
theorem rayleigh_continuous_transverse_zero_physical (Pr : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) :
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    ∃ u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
      Continuous u ∧ u 0 = u₀ ∧ ∀ t : ℝ≥0,
        Fourier (u t) =ᵐ[volume] fun ξ =>
          rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) ξ (Fourier u₀ ξ) := by
  sorry

/-- Mixed Plancherel isometry on the horizontal plane and vertical circle. -/
theorem rayleigh_continuous_mixed_plancherel (period : ℝ) [Fact (0 < period)] :
    let Vertical := Lp ℂ 2 (haarAddCircle (T := period))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Spectral := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℤ, ℂ)) 2
    ∃ U : Physical ≃ₗᵢ[ℂ] Spectral, ∀ f : Physical, U f =ᵐ[volume] fun ξ =>
      (AddCircle.fourierBasis (T := period)).repr
        ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical f) ξ) := by
  sorry

/-- The isometric unpacking is onto. The coefficient sequence is recovered
almost everywhere as the norm limit of its finite coordinate truncations. -/
theorem rayleigh_continuous_sequence_product_plancherel :
    ∃ L : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency) ≃ₗᵢ[ℂ]
      Lp ℂ 2 rayleighContinuousSpectralMeasure,
      ∀ f, L f =ᵐ[rayleighContinuousSpectralMeasure] fun q => f q.1 q.2 := by
  sorry

/-- Actual coupled trajectories for arbitrary physical-horizontal data
in the three positive-vertical coefficient Hilbert spaces. The vertical
index remains in coefficient form. -/
theorem rayleigh_continuous_positive_coefficients_physical (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (B : H ≃ₗᵢ[ℂ] Lp ℂ 2 rayleighContinuousSpectralMeasure) (u : ℝ≥0 → Fin 3 → H),
      (∀ f : H, B f =ᵐ[rayleighContinuousSpectralMeasure] fun q => f q.1 q.2) ∧
      Continuous u ∧ u 0 = u₀ ∧ ∀ (t : ℝ≥0) (i : Fin 3),
        B (Fourier (u t i)) =ᵐ[rayleighContinuousSpectralMeasure] fun q =>
          rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2)
              (rayleighPositivePack (fun j => B (Fourier (u₀ j)) q))) i := by
  sorry

/-- Recover the evolved vertical coefficient sequence directly at almost
all horizontal frequencies, with its coordinates valid simultaneously. -/
theorem rayleigh_continuous_positive_coefficients_unpacked (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ u : ℝ≥0 → Fin 3 → H, Continuous u ∧ u 0 = u₀ ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
        Fourier (u t i) ξ n = rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • ξ, n)
            (rayleighPositivePack (fun j => Fourier (u₀ j) ξ n))) i := by
  sorry

end Coelestis.ContinuumMechanics
