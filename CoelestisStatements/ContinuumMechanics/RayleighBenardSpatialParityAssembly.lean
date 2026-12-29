import CoelestisStatements.ContinuumMechanics.RayleighBenardThreeDimensionalTorus
import CoelestisStatements.ContinuumMechanics.RayleighBenardTorusParity

/-!
# FL-20 · Real spatial fields and free-slip parity

For the three-dimensional horizontally periodic layer, vertical reflection
makes the longitudinal and temperature amplitudes odd and the transverse
amplitude even. Under full wavevector reversal the transverse polarization
changes sign. Its scalar amplitude therefore has the negative conjugation
symmetry that produces real Cartesian velocity.

The signed polarizations and pressure multiplier convert these modal symmetries
into the even horizontal velocities and pressure, odd vertical velocity and
temperature, and real fields in the full nonzero-horizontal reconstruction.
Strong plate traces follow for continuous representatives with the required
vertical differentiability.
-/

set_option autoImplicit false
open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "Spatialμ" => Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "SpatialLayer" => Lp ℂ 2 Spatialμ
local notation "Zmask" => (fun i : Fin 3 => decide (i = 2))
local notation "Rz" => rayleighTorusReflect Zmask

/-- The synthesized nonzero-horizontal periodic solution inherits real-valuedness and
vertical parity from its initial Fourier data. The exact reconstruction includes pressure. -/
theorem rayleigh_benard_spatial_torus_physical_parity (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (a₀ b₀ θ₀ : SpatialLayer)
    (hActive : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
    (hTransverse : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0)
    (hReflect : ∀ j : Fin 3 → ℤ,
      mFourierBasis.repr a₀ (Rz j) = -mFourierBasis.repr a₀ j ∧
      mFourierBasis.repr b₀ (Rz j) = mFourierBasis.repr b₀ j ∧
      mFourierBasis.repr θ₀ (Rz j) = -mFourierBasis.repr θ₀ j)
    (hHermitian : ∀ j : Fin 3 → ℤ,
      mFourierBasis.repr a₀ (-j) = conj (mFourierBasis.repr a₀ j) ∧
      mFourierBasis.repr b₀ (-j) = -conj (mFourierBasis.repr b₀ j) ∧
      mFourierBasis.repr θ₀ (-j) = conj (mFourierBasis.repr θ₀ j)) :
    ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (u v w θ p : ℝ≥0 → SpatialLayer),
      (∀ j, A j 0 = mFourierBasis.repr a₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) ∧
      (∀ j, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A j t = 0 ∧ T j t = 0) ∧
      (∀ j, (j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let k := Real.sqrt (x ^ 2 + y ^ 2)
        let q := k ^ 2 + z ^ 2
        let s := k / Real.sqrt q
        HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
          ((Pr * Ra * s : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) ((s : ℂ) * A j t - (q : ℂ) * T j t) t) ∧
      (∀ j t, 0 ≤ t →
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
          (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        let B := (Real.exp (-(Pr * q) * t) : ℂ) * mFourierBasis.repr b₀ j
        mFourierBasis.repr (u t) j = (l.1 : ℂ) * A j t + (r.1 : ℂ) * B ∧
        mFourierBasis.repr (v t) j = (l.2.1 : ℂ) * A j t + (r.2.1 : ℂ) * B ∧
        mFourierBasis.repr (w t) j = (l.2.2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T j t ∧
        (j 0 = 0 → j 1 = 0 → B = 0) ∧
        (x : ℂ) * mFourierBasis.repr (u t) j + (y : ℂ) * mFourierBasis.repr (v t) j +
          (z : ℂ) * mFourierBasis.repr (w t) j = 0) ∧
      ∀ t : ℝ≥0,
        (∀ᵐ x ∂Spatialμ,
          u t (Rz x) = u t x ∧ v t (Rz x) = v t x ∧
          w t (Rz x) = -w t x ∧ θ t (Rz x) = -θ t x ∧ p t (Rz x) = p t x) ∧
        (∀ᵐ x ∂Spatialμ,
          (u t x).im = 0 ∧ (v t x).im = 0 ∧ (w t x).im = 0 ∧
            (θ t x).im = 0 ∧ (p t x).im = 0) := by
  sorry

/-- A continuous representative of an odd real L² field has zero physical
temperature or impermeable vertical velocity at both plates. -/
theorem rayleigh_spatial_odd_real_plate_trace (f : SpatialLayer)
    (g : C(UnitAddTorus (Fin 3), ℂ))
    (hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[Spatialμ] (f : UnitAddTorus (Fin 3) → ℂ))
    (hOdd : ∀ᵐ x ∂Spatialμ, f (Rz x) = -f x)
    (hReal : ∀ᵐ x ∂Spatialμ, (f x).im = 0) :
    (∀ x, (g x).im = 0) ∧
      ∀ x, (g (rayleighTorusVerticalLine x 0)).re = 0 ∧
        (g (rayleighTorusVerticalLine x 1)).re = 0 := by
  sorry

/-- An even real L² horizontal component has free-slip plate derivatives for
any continuous representative differentiable in the physical vertical direction there. -/
theorem rayleigh_spatial_even_real_plate_derivative (f : SpatialLayer)
    (g : C(UnitAddTorus (Fin 3), ℂ))
    (hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[Spatialμ] (f : UnitAddTorus (Fin 3) → ℂ))
    (hEven : ∀ᵐ x ∂Spatialμ, f (Rz x) = f x)
    (hReal : ∀ᵐ x ∂Spatialμ, (f x).im = 0) :
    (∀ x, (g x).im = 0) ∧
      ∀ x : UnitAddTorus (Fin 3),
        DifferentiableAt ℝ (fun z => g (rayleighTorusVerticalLine x z)) 0 →
        DifferentiableAt ℝ (fun z => g (rayleighTorusVerticalLine x z)) 1 →
        deriv (fun z => (g (rayleighTorusVerticalLine x z)).re) 0 = 0 ∧
          deriv (fun z => (g (rayleighTorusVerticalLine x z)).re) 1 = 0 := by
  sorry

end Coelestis.ContinuumMechanics
