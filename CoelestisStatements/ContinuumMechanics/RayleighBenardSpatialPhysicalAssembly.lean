import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardTorusParity

/-!
# FL-20 · Real periodic Cartesian evolution with plate parity

The full periodic Cartesian Fourier equations preserve reflection in the
vertical coordinate and complex conjugation with frequency reversal. Fourier
uniqueness and the Hilbert basis transfer these symmetries to the actual
arbitrary-data velocity and temperature fields. The reflected coordinates
encode the free-slip and isothermal plate symmetries.
-/

set_option autoImplicit false

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp Topology

namespace Coelestis.ContinuumMechanics

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Reflecting the vertical Fourier coordinate preserves the Cartesian
system when the vertical velocity and temperature are odd, and the
two horizontal velocities and pressure are even. -/
theorem rayleigh_benard_spatial_cartesian_modal_reflection (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P) :
    let R := rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))
    RayleighSpatialCartesianModes step₁ step₂ Pr Ra
      (fun j t => U (R j) t) (fun j t => V (R j) t) (fun j t => -W (R j) t)
      (fun j t => -T (R j) t) (fun j t => P (R j) t) := by
  sorry

open scoped ComplexConjugate

/-- Complex conjugation combined with total frequency reversal preserves
the Cartesian Fourier equations, the symmetry of a real physical flow. -/
theorem rayleigh_benard_spatial_cartesian_modal_conjugation (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P) :
    RayleighSpatialCartesianModes step₁ step₂ Pr Ra
      (fun j t => conj (U (-j) t)) (fun j t => conj (V (-j) t))
      (fun j t => conj (W (-j) t)) (fun j t => conj (T (-j) t)) (fun j t => conj (P (-j) t)) := by
  sorry

/-- All Cartesian modes preserve the reflection and Hermitian symmetries
of their initial horizontal velocities, vertical velocity and temperature. -/
theorem rayleigh_benard_spatial_cartesian_preserves_symmetries (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P)
    (hParity : ∀ j : Fin 3 → ℤ, let R := rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))
      U (R j) 0 = U j 0 ∧ V (R j) 0 = V j 0 ∧ W (R j) 0 = -W j 0 ∧ T (R j) 0 = -T j 0)
    (hReal : ∀ j : Fin 3 → ℤ,
      U (-j) 0 = conj (U j 0) ∧ V (-j) 0 = conj (V j 0) ∧
      W (-j) 0 = conj (W j 0) ∧ T (-j) 0 = conj (T j 0)) :
    (∀ (j : Fin 3 → ℤ) (t : ℝ), let R := rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))
      U (R j) t = U j t ∧ V (R j) t = V j t ∧ W (R j) t = -W j t ∧ T (R j) t = -T j t) ∧
    ∀ (j : Fin 3 → ℤ) (t : ℝ),
      U (-j) t = conj (U j t) ∧ V (-j) t = conj (V j t) ∧
      W (-j) t = conj (W j t) ∧ T (-j) t = conj (T j t) := by
  sorry

open scoped ComplexConjugate

/-- An odd vertical datum has zero middle Fourier coefficient on each
horizontal frequency of the reflected layer. -/
theorem rayleigh_benard_spatial_odd_zero_coefficient (f : SpatialLayer)
    (h : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))),
      f (rayleighTorusReflect (fun i : Fin 3 => decide (i = 2)) x) = -f x) :
    ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr f j = 0 := by
  sorry

local notation "SpatialVolume" => Measure.pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "ReflectVertical" => rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))

/-- Equality almost everywhere under reflection encodes the physical
boundary symmetry of a field on the doubled layer. -/
def RayleighSpatialPlateParity (f : SpatialLayer) (c : ℂ) : Prop :=
  ∀ᵐ x ∂SpatialVolume, f (ReflectVertical x) = c * f x

/-- The reflected Cartesian initial-value fields are strongly continuous
and have the real and vertical parity symmetries of the physical data.
Their Fourier coefficients solve momentum and heat at every frequency. -/
theorem rayleigh_benard_spatial_periodic_physical_ivp (step₁ step₂ Pr Ra : ℝ)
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
        (∀ᵐ x ∂SpatialVolume, ((θ t) x).im = 0) := by
  sorry

end Coelestis.ContinuumMechanics
