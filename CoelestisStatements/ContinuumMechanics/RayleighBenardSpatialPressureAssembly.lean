import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialPhysicalAssembly

/-!
# FL-20 · Periodic pressure in the zero-mean gauge

A bounded Poisson multiplier reconstructs pressure on the reflected layer
from the real odd temperature field. It preserves the correct pressure
reality and even reflection symmetry. Replacing pressure by this
representative leaves its gradient and the Cartesian evolution unchanged.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp ComplexConjugate

namespace Coelestis.ContinuumMechanics

local notation "SpatialVolume" => Measure.pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "SpatialLayer" => Lp ℂ 2 SpatialVolume
local notation "ReflectVertical" => rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))

/-- The periodic pressure multiplier, with mean zero at the zero
space frequency. -/
noncomputable def rayleighSpatialPressure (step₁ step₂ Pr Ra : ℝ) (j : Fin 3 → ℤ) : ℂ :=
  let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
  let q := x ^ 2 + y ^ 2 + z ^ 2
  ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I

/-- Solving pressure Poisson for a reflected real temperature gives a
strongly continuous, real, even pressure in the zero-mean gauge. -/
theorem rayleigh_benard_spatial_physical_pressure (step₁ step₂ Pr Ra : ℝ)
    (θ : ℝ≥0 → SpatialLayer) (hθ : Continuous θ)
    (hParity : ∀ t, RayleighSpatialPlateParity (θ t) (-1))
    (hReal : ∀ t, ∀ᵐ x ∂SpatialVolume, ((θ t) x).im = 0) :
    ∃ p : ℝ≥0 → SpatialLayer, Continuous p ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        mFourierBasis.repr (p t) j =
          rayleighSpatialPressure step₁ step₂ Pr Ra j * mFourierBasis.repr (θ t) j) ∧
      ∀ t, mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0 ∧
        RayleighSpatialPlateParity (p t) 1 ∧ (∀ᵐ x ∂SpatialVolume, ((p t) x).im = 0) := by
  sorry

/-- Replacing pressure by the Poisson multiplier imposes the canonical gauge
without changing the three momentum equations or the temperature evolution. -/
theorem rayleigh_benard_spatial_canonical_pressure_modes (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P) :
    RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T
      (fun j t => rayleighSpatialPressure step₁ step₂ Pr Ra j * T j t) := by
  sorry

/-- The physical periodic Cartesian evolution together with its mean-zero,
real and vertically even pressure. -/
theorem rayleigh_benard_spatial_periodic_real_pressure_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hParity : RayleighSpatialPlateParity u₀ 1 ∧ RayleighSpatialPlateParity v₀ 1 ∧
      RayleighSpatialPlateParity w₀ (-1) ∧ RayleighSpatialPlateParity θ₀ (-1))
    (hReal : (∀ᵐ x ∂SpatialVolume, (u₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (v₀ x).im = 0) ∧ (∀ᵐ x ∂SpatialVolume, (w₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (θ₀ x).im = 0))
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
        mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t ∧
        (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0) ∧
      RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P ∧
      ∀ t : ℝ≥0, RayleighSpatialPlateParity (u t) 1 ∧ RayleighSpatialPlateParity (v t) 1 ∧
        RayleighSpatialPlateParity (w t) (-1) ∧ RayleighSpatialPlateParity (θ t) (-1) ∧
        (∀ᵐ x ∂SpatialVolume, ((u t) x).im = 0) ∧
        (∀ᵐ x ∂SpatialVolume, ((v t) x).im = 0) ∧
        (∀ᵐ x ∂SpatialVolume, ((w t) x).im = 0) ∧
        (∀ᵐ x ∂SpatialVolume, ((θ t) x).im = 0) ∧
        mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0 ∧ RayleighSpatialPlateParity (p t) 1 ∧
        (∀ᵐ x ∂SpatialVolume, ((p t) x).im = 0) := by
  sorry

end Coelestis.ContinuumMechanics
