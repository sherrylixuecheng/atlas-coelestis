import CoelestisStatements.ContinuumMechanics.RayleighBenardThreeDimensionalTorus
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# FL-20 · Positive-time Fourier regularity on the periodic layer

The Gaussian multiplier of the active evolution gives absolutely summable
polynomially weighted Fourier coefficients on positive-time strips. Absolute
summability gives the continuous representative of an existing L² field.
Weighted coefficient bounds justify two spatial derivatives along each
physical coordinate and time differentiation of the Fourier series.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Gaussian diffusion controls every polynomial frequency weight on the integer line. -/
theorem rayleigh_integer_gaussian_weight (c : ℝ) (hc : 0 < c) (p : ℕ) :
    Summable (fun n : ℤ => (n.natAbs : ℝ) ^ p * Real.exp (-c * (n.natAbs : ℝ) ^ 2)) := by
  sorry

/-- Every coordinatewise derivative weight has a summable Gaussian majorant on
the Fourier lattice of a three-dimensional product torus. -/
theorem rayleigh_product_gaussian_weight (c₁ c₂ c₃ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : ℤ × ℤ × ℤ =>
      (j.1.natAbs : ℝ) ^ p₁ * (j.2.1.natAbs : ℝ) ^ p₂ * (j.2.2.natAbs : ℝ) ^ p₃ *
        Real.exp (-c₁ * (j.1.natAbs : ℝ) ^ 2 - c₂ * (j.2.1.natAbs : ℝ) ^ 2 -
          c₃ * (j.2.2.natAbs : ℝ) ^ 2)) := by
  sorry

/-- Along a physical coordinate line, differentiation of an absolutely
summable weighted Fourier series multiplies its coefficients by (iomega). -/
theorem rayleigh_fourier_line_deriv {ι : Type*} (ω : ι → ℝ) (c : ι → ℂ)
    (h₀ : Summable fun j => ‖c j‖)
    (h₁ : Summable fun j => |ω j| * ‖c j‖) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j, c j * Complex.exp ((ω j * s : ℝ) * Complex.I))
      (∑' j, ((ω j : ℂ) * Complex.I) * (c j * Complex.exp ((ω j * r : ℝ) * Complex.I))) r := by
  sorry

/-- The Laplace Fourier symbol follows from a second differentiation
of the corresponding coordinate Fourier series. -/
theorem rayleigh_fourier_line_second_deriv {ι : Type*} (ω : ι → ℝ) (c : ι → ℂ)
    (h₀ : Summable fun j => ‖c j‖)
    (h₁ : Summable fun j => |ω j| * ‖c j‖)
    (h₂ : Summable fun j => |ω j| ^ 2 * ‖c j‖) (r : ℝ) :
    HasDerivAt
      (deriv fun s : ℝ => ∑' j, c j * Complex.exp ((ω j * s : ℝ) * Complex.I))
      (∑' j, (-(ω j : ℂ) ^ 2) * (c j * Complex.exp ((ω j * r : ℝ) * Complex.I))) r := by
  sorry

open MeasureTheory UnitAddTorus
open scoped ENNReal lp

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Absolute summability of the Fourier coefficients yields the continuous
representative of the already synthesized L² field. -/
theorem rayleigh_spatial_fourier_continuous_representative (f : SpatialLayer)
    (h : Summable fun j : Fin 3 → ℤ => ‖mFourierBasis.repr f j‖) :
    ∃ F : C(UnitAddTorus (Fin 3), ℂ),
      F.toLp 2 (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))) ℂ = f ∧
      ∀ x, F x = ∑' j : Fin 3 → ℤ, mFourierBasis.repr f j * mFourier j x := by
  sorry

/-- The wavenumber Gaussian dominates any monomial weight on the actual
three-coordinate Fourier lattice. -/
theorem rayleigh_spatial_gaussian_weight (step₁ step₂ rate : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hRate : 0 < rate) (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : Fin 3 → ℤ =>
      ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ *
        Real.exp (-rate *
          ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2))) := by
  sorry

/-- A squared modal diffusion estimate implies a uniform Gaussian bound on
the amplitudes throughout any closed strictly positive time strip. -/
theorem rayleigh_strip_amplitude_majorant (c d M τ H t q : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (ht₁ : τ ≤ t) (ht₂ : t ≤ H) (a b : ℂ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ M ^ 2 * Real.exp ((c - 2 * d * q) * t)) :
    ‖a‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) * q) ∧
    ‖b‖ ≤ M * Real.exp (c * H / 2) * Real.exp (-(d * τ) * q) := by
  sorry

/-- An actual Gaussian coefficient bound supplies absolute Fourier
summability with any coordinatewise polynomial weight. -/
theorem rayleigh_spatial_weighted_coefficients (step₁ step₂ rate M : ℝ)
    (h₁ : 0 < step₁) (h₂ : 0 < step₂) (hRate : 0 < rate)
    (G : (Fin 3 → ℤ) → ℂ)
    (hCoeff : ∀ j : Fin 3 → ℤ,
      ‖G j‖ ≤ M * Real.exp (-rate *
        ((step₁ * (j 0 : ℝ)) ^ 2 + (step₂ * (j 1 : ℝ)) ^ 2 + (Real.pi * (j 2 : ℝ)) ^ 2)))
    (p₁ p₂ p₃ : ℕ) :
    Summable (fun j : Fin 3 → ℤ =>
      ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖G j‖) := by
  sorry

/-- The three physical coordinate scales correspond to unit-circle shifts
by dᵢ r / (2π) for a displacement r. The vertical scale is π
and the resulting physical vertical period is two. -/
noncomputable def rayleighSpatialShift (step₁ step₂ : ℝ) (x : UnitAddTorus (Fin 3))
    (i : Fin 3) (r : ℝ) : UnitAddTorus (Fin 3) :=
  x + Pi.single i (((![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * r / (2 * Real.pi) : ℝ) :
    UnitAddCircle)

/-- A physical coordinate shift multiplies a Fourier character by
the expected angular-wavenumber phase. -/
theorem rayleigh_mFourier_spatial_shift (step₁ step₂ : ℝ) (j : Fin 3 → ℤ)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) (r : ℝ) :
    mFourier j (rayleighSpatialShift step₁ step₂ x i r) =
      mFourier j x * Complex.exp ((((![step₁, step₂, Real.pi] : Fin 3 → ℝ) i *
        (j i : ℝ)) * r : ℝ) * Complex.I) := by
  sorry

/-- The continuous Fourier reconstruction has two derivatives along
each physical line when the corresponding weighted coefficients are
absolutely summable. The Laplacian uses the second derivative on each line. -/
theorem rayleigh_spatial_fourier_line_derivatives (step₁ step₂ : ℝ)
    (f : UnitAddTorus (Fin 3) → ℂ) (G : (Fin 3 → ℤ) → ℂ)
    (hf : ∀ x, f x = ∑' j : Fin 3 → ℤ, G j * mFourier j x)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3)
    (h₀ : Summable fun j => ‖G j‖)
    (h₁ : Summable fun j : Fin 3 → ℤ =>
      |(![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)| * ‖G j‖)
    (h₂ : Summable fun j : Fin 3 → ℤ =>
      |(![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)| ^ 2 * ‖G j‖) :
    let ω := fun j : Fin 3 → ℤ => (![step₁, step₂, Real.pi] : Fin 3 → ℝ) i * (j i : ℝ)
    let g := fun r => f (rayleighSpatialShift step₁ step₂ x i r)
    HasDerivAt g (∑' j : Fin 3 → ℤ, ((ω j : ℂ) * Complex.I) * (G j * mFourier j x)) 0 ∧
    HasDerivAt (deriv g) (∑' j : Fin 3 → ℤ, (-(ω j : ℂ) ^ 2) * (G j * mFourier j x)) 0 := by
  sorry

/-- A uniform summable bound on the evaluated time derivatives justifies
termwise time differentiation of the Fourier reconstruction on an open strip. -/
theorem rayleigh_spatial_fourier_time_deriv (x : UnitAddTorus (Fin 3))
    (τ H t : ℝ) (ht : t ∈ Set.Ioo τ H) (G D : (Fin 3 → ℤ) → ℝ → ℂ)
    (M : (Fin 3 → ℤ) → ℝ) (hM : Summable M)
    (hG : Summable fun j => ‖G j t‖)
    (hD : ∀ j r, r ∈ Set.Ioo τ H → HasDerivAt (G j) (D j r) r ∧ ‖D j r‖ ≤ M j) :
    HasDerivAt (fun r => ∑' j : Fin 3 → ℤ, G j r * mFourier j x)
      (∑' j : Fin 3 → ℤ, D j t * mFourier j x) t := by
  sorry

/-- Diffusive damping in the actual active ODE gives summability for every
spatial derivative weight on a strictly positive time strip. The initial
uniform coefficient bound follows from the Hilbert basis and arbitrary
square-integrable initial amplitudes. -/
theorem rayleigh_spatial_active_amplitude_summability (step₁ step₂ Pr Ra τ H : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (hτ : 0 < τ)
    (a₀ θ₀ : SpatialLayer) (A T : (Fin 3 → ℤ) → ℝ → ℂ)
    (hEnergy : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      let q := x ^ 2 + y ^ 2 + z ^ 2
      ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
        (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
          Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) :
    ∀ (t : ℝ) (_ : τ ≤ t) (_ : t ≤ H) (p₁ p₂ p₃ : ℕ),
      Summable (fun j : Fin 3 → ℤ =>
        ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖A j t‖) ∧
      Summable (fun j : Fin 3 → ℤ =>
        ((j 0).natAbs : ℝ) ^ p₁ * ((j 1).natAbs : ℝ) ^ p₂ * ((j 2).natAbs : ℝ) ^ p₃ * ‖T j t‖) := by
  sorry

end Coelestis.ContinuumMechanics
