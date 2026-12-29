import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardVerticalCoefficientParity

/-!
# FL-20 · Continuous horizontal and bounded vertical reconstruction

The normalized sine or cosine expansion and horizontal Plancherel inverse
produce actual strongly continuous L² trajectories on the plane times the
reflected vertical circle. The signed Fourier coefficients of the odd and
even vertical extensions are specified for every time and almost every
horizontal frequency.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped ENNReal NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Turn any strongly continuous positive sine-coefficient trajectory into
physical horizontal/vertical fields on the doubled interval. The mixed
Fourier coefficients are exactly those of the normalized odd extension. -/
theorem rayleigh_continuous_odd_vertical_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = (-Complex.I * ρ) * Fourier (u t) ξ n ∧
        c (-((n : ℤ) + 1)) = (Complex.I * ρ) * Fourier (u t) ξ n := by
  sorry

/-- Turn any strongly continuous cosine-coefficient trajectory into
physical horizontal/vertical fields on the doubled interval. The mixed
Fourier coefficients are exactly those of the normalized even extension. -/
theorem rayleigh_continuous_even_vertical_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = Fourier (u t) ξ 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = ρ * Fourier (u t) ξ (n + 1) ∧
        c (-((n : ℤ) + 1)) = ρ * Fourier (u t) ξ (n + 1) := by
  sorry

/-- Positive cosine coefficients give a physical even vertical field with
zero constant coefficient. The horizontal Fourier transform is unchanged. -/
theorem rayleigh_continuous_positive_cosine_reconstruction
    (u : ℝ≥0 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = ρ * Fourier (u t) ξ n ∧
        c (-((n : ℤ) + 1)) = ρ * Fourier (u t) ξ n := by
  sorry


/-- Every physical field with odd vertical Fourier parity has an L² positive
sine coefficient field, recovered by the bounded inverse on the odd range. -/
theorem rayleigh_continuous_decode_odd_vertical :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = -c j) →
      ∃ u : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = (-Complex.I * ρ) * Fourier u ξ n ∧
          c (-((n : ℤ) + 1)) = (Complex.I * ρ) * Fourier u ξ n := by
  sorry

/-- Every physical field with even vertical Fourier parity has an L² cosine
coefficient field, including its vertical constant coefficient. -/
theorem rayleigh_continuous_decode_even_vertical :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = c j) →
      ∃ u : H, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = Fourier u ξ 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = ρ * Fourier u ξ (n + 1) ∧
          c (-((n : ℤ) + 1)) = ρ * Fourier u ξ (n + 1) := by
  sorry

/-- Separate positive cosine coefficients and the constant coefficient of any
physical field with even vertical Fourier parity. -/
theorem rayleigh_continuous_decode_even_sectors :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let H₀ := Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let Fourier₀ := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v : Physical, (∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
      ∀ j : ℤ, c (-j) = c j) →
      ∃ (u : H) (u₀ : H₀), ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier v ξ)
        c 0 = Fourier₀ u₀ ξ ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = ρ * Fourier u ξ n ∧
          c (-((n : ℤ) + 1)) = ρ * Fourier u ξ n := by
  sorry

/-- Lift a scalar horizontal trajectory to the vertical-constant sector. -/
theorem rayleigh_continuous_constant_vertical_reconstruction
    (u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency))
    (hu : Continuous u) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    let PhysicalFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    ∃ v : ℝ≥0 → Physical, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency),
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (PhysicalFourier (v t) ξ)
      c 0 = Fourier (u t) ξ ∧ ∀ j : ℤ, j ≠ 0 → c j = 0 := by
  sorry

end Coelestis.ContinuumMechanics
