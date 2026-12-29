import Coelestis.ContinuumMechanics.RayleighBenardSpatialPhysicalAssembly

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

open private rayleighFourierMultiplier rayleighLayerPressureMultiplier_bound
  from Coelestis.ContinuumMechanics.RayleighBenardProductTorus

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

set_option maxHeartbeats 650000 in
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
  let b := mFourierBasis (d := Fin 3)
  let c := rayleighSpatialPressure step₁ step₂ Pr Ra
  have hc (j : Fin 3 → ℤ) : ‖c j‖ ≤ |Pr * Ra| / Real.pi := by
    let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
    let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
    let k := Real.sqrt (x ^ 2 + y ^ 2)
    let i : Fin 2 → ℤ := ![1, j 2]
    have h := rayleighLayerPressureMultiplier_bound k Pr Ra i
    have hi₀ : i 0 = 1 := rfl
    have hi₁ : i 1 = j 2 := rfl
    have hk : k ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    simpa only [c, rayleighSpatialPressure, rayleighLayerPressureMultiplier,
      rayleighLayerHorizontal, rayleighLayerVertical, hi₀, hi₁, Int.cast_one, mul_one, hk,
      x, y, rayleighSpatialWavenumbers] using h
  let L := rayleighFourierMultiplier c (|Pr * Ra| / Real.pi) (by positivity) hc
  let p := fun t => b.repr.symm (L (b.repr (θ t)))
  have hp : Continuous p := b.repr.symm.continuous.comp (L.continuous.comp (b.repr.continuous.comp hθ))
  have hCoeff (t : ℝ≥0) (j : Fin 3 → ℤ) : mFourierBasis.repr (p t) j =
      c j * mFourierBasis.repr (θ t) j := by
    change b.repr (b.repr.symm (L (b.repr (θ t)))) j = c j * b.repr (θ t) j
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hFlip (j : Fin 3 → ℤ) : c (ReflectVertical j) = -c j := by
    simp only [c, rayleighSpatialPressure, rayleighSpatialWavenumbers, rayleighTorusReflect]
    norm_num [mul_neg, neg_sq, div_neg, mul_assoc]
    ring
  have hNeg (j : Fin 3 → ℤ) : c (-j) = conj (c j) := by
    simp only [c, rayleighSpatialPressure, rayleighSpatialWavenumbers, Pi.neg_apply, Int.cast_neg,
      mul_neg, neg_sq, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  refine ⟨p, hp, hCoeff, ?_⟩
  intro t
  have hTPar := (rayleigh_mFourierBasis_parity_iff (fun i : Fin 3 => decide (i = 2))
    (θ t) (-1)).mpr (hParity t)
  have hTReal := (rayleigh_mFourierBasis_reality_iff (θ t)).mpr (hReal t)
  refine ⟨?_, (rayleigh_mFourierBasis_parity_iff _ (p t) 1).mp ?_,
    (rayleigh_mFourierBasis_reality_iff (p t)).mp ?_⟩
  · simp [hCoeff, c, rayleighSpatialPressure, rayleighSpatialWavenumbers]
  · intro j
    rw [hCoeff, hCoeff, hFlip, hTPar]
    ring
  · intro j
    rw [hCoeff, hCoeff, hNeg, hTReal, map_mul]

set_option maxHeartbeats 900000 in
/-- Replacing pressure by the Poisson multiplier imposes the canonical gauge
without changing the three momentum equations or the temperature evolution. -/
theorem rayleigh_benard_spatial_canonical_pressure_modes (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P) :
    RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T
      (fun j t => rayleighSpatialPressure step₁ step₂ Pr Ra j * T j t) := by
  intro j t
  let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := x ^ 2 + y ^ 2 + z ^ 2
  let Q := rayleighSpatialPressure step₁ step₂ Pr Ra j * T j t
  have hP : -(q : ℂ) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t :=
    (h j t).2.2.2.2
  obtain ⟨hx, hy, hz⟩ := rayleigh_benard_spatial_pressure_gradient x y z Pr Ra (T j t) (P j t) hP
  have hEq (k : ℝ) (hk : (k : ℂ) * P j t = (k : ℂ) * Q) :
      -(Complex.I * (k : ℂ)) * P j t = -(Complex.I * (k : ℂ)) * Q := by
    calc
      _ = -Complex.I * ((k : ℂ) * P j t) := by ring
      _ = -Complex.I * ((k : ℂ) * Q) := congrArg (-Complex.I * ·) hk
      _ = _ := by ring
  change HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
    HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
    HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * W j t +
      ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
    HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
    -(q : ℂ) * Q = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t
  rw [← hEq x hx, ← hEq y hy, ← hEq z hz]
  refine ⟨(h j t).1, (h j t).2.1, (h j t).2.2.1, (h j t).2.2.2.1, ?_⟩
  change -(q : ℂ) * (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T j t) =
    Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t
  by_cases hq : q = 0
  · have hzSq : z ^ 2 = 0 := by
      dsimp only [q] at hq
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hZ : z = 0 := eq_zero_of_pow_eq_zero hzSq
    rw [hZ]
    simp [hq]
  · push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hq]

set_option maxHeartbeats 1000000 in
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
  obtain ⟨u, v, w, θ, _, U, V, W, T, P, hu, hv, hw, hθ, _, hu₀, hv₀, hw₀, hθ₀,
      hR, hODE, hPhysics⟩ :=
    rayleigh_benard_spatial_periodic_physical_ivp step₁ step₂ Pr Ra hs₁ hs₂ hPr u₀ v₀ w₀ θ₀
      hParity hReal hDiv
  obtain ⟨p, hp, hpR, hpPhysics⟩ :=
    rayleigh_benard_spatial_physical_pressure step₁ step₂ Pr Ra θ hθ
      (fun t => (hPhysics t).2.2.2.1) (fun t => (hPhysics t).2.2.2.2.2.2.2)
  let Q := fun j t => rayleighSpatialPressure step₁ step₂ Pr Ra j * T j t
  refine ⟨u, v, w, θ, p, U, V, W, T, Q, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀, ?_,
    rayleigh_benard_spatial_canonical_pressure_modes step₁ step₂ Pr Ra U V W T P hODE, ?_⟩
  · intro t j
    obtain ⟨hUR, hVR, hWR, hTR, _, hD⟩ := hR t j
    refine ⟨hUR, hVR, hWR, hTR, ?_, hD⟩
    change mFourierBasis.repr (p t) j = rayleighSpatialPressure step₁ step₂ Pr Ra j * T j t
    rw [hpR]
    exact congrArg (rayleighSpatialPressure step₁ step₂ Pr Ra j * ·) hTR
  · intro t
    obtain ⟨huP, hvP, hwP, hθP, huR, hvR, hwR, hθR⟩ := hPhysics t
    exact ⟨huP, hvP, hwP, hθP, huR, hvR, hwR, hθR, hpPhysics t⟩

end Coelestis.ContinuumMechanics
