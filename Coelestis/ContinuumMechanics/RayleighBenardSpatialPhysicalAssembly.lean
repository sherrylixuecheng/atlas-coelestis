import Coelestis.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly
import Coelestis.ContinuumMechanics.RayleighBenardTorusParity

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

set_option maxHeartbeats 1400000 in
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
  let R := rayleighTorusReflect (fun i : Fin 3 => decide (i = 2)) (G := ℤ)
  change RayleighSpatialCartesianModes step₁ step₂ Pr Ra
    (fun j t => U (R j) t) (fun j t => V (R j) t) (fun j t => -W (R j) t)
    (fun j t => -T (R j) t) (fun j t => P (R j) t)
  intro j t
  let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hRj : rayleighSpatialWavenumbers step₁ step₂ (R j) = (x, y, -z) := by
    simp [R, x, y, z, rayleighTorusReflect, rayleighSpatialWavenumbers, mul_neg]
  have hEq := h (R j) t
  dsimp only [RayleighSpatialCartesianModes] at hEq
  have h0 : HasDerivAt (U (R j)) (-(Complex.I * (x : ℂ)) * P (R j) t -
      ((Pr * q : ℝ) : ℂ) * U (R j) t) t ∧
    HasDerivAt (V (R j)) (-(Complex.I * (y : ℂ)) * P (R j) t -
      ((Pr * q : ℝ) : ℂ) * V (R j) t) t ∧
    HasDerivAt (W (R j)) (-(Complex.I * ((-z : ℝ) : ℂ)) * P (R j) t -
      ((Pr * q : ℝ) : ℂ) * W (R j) t + ((Pr * Ra : ℝ) : ℂ) * T (R j) t) t ∧
    HasDerivAt (T (R j)) (W (R j) t - (q : ℂ) * T (R j) t) t ∧
    (-(q : ℂ)) * P (R j) t = Complex.I * ((Pr * Ra * -z : ℝ) : ℂ) * T (R j) t := by
    simpa only [hRj, neg_sq, q] using hEq
  refine ⟨h0.1, h0.2.1, ?_, ?_, ?_⟩
  · refine h0.2.2.1.neg.congr_deriv ?_
    change -( -(Complex.I * ((-z : ℝ) : ℂ)) * P (R j) t -
      ((Pr * q : ℝ) : ℂ) * W (R j) t + ((Pr * Ra : ℝ) : ℂ) * T (R j) t) =
      -(Complex.I * (z : ℂ)) * P (R j) t - ((Pr * q : ℝ) : ℂ) * (-W (R j) t) +
        ((Pr * Ra : ℝ) : ℂ) * (-T (R j) t)
    push_cast
    ring
  · refine h0.2.2.2.1.neg.congr_deriv ?_
    change -(W (R j) t - (q : ℂ) * T (R j) t) = -W (R j) t - (q : ℂ) * (-T (R j) t)
    ring
  · have hP := h0.2.2.2.2
    change (-(q : ℂ)) * P (R j) t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * (-T (R j) t)
    rw [hP]
    push_cast
    ring

open scoped ComplexConjugate

set_option maxHeartbeats 1400000 in
/-- Complex conjugation combined with total frequency reversal preserves
the Cartesian Fourier equations, the symmetry of a real physical flow. -/
theorem rayleigh_benard_spatial_cartesian_modal_conjugation (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P) :
    RayleighSpatialCartesianModes step₁ step₂ Pr Ra
      (fun j t => conj (U (-j) t)) (fun j t => conj (V (-j) t))
      (fun j t => conj (W (-j) t)) (fun j t => conj (T (-j) t)) (fun j t => conj (P (-j) t)) := by
  intro j t
  let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
  let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
  let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hRj : rayleighSpatialWavenumbers step₁ step₂ (-j) = (-x, -y, -z) := by
    simp [x, y, z, rayleighSpatialWavenumbers, Pi.neg_apply, mul_neg]
  have h0 : HasDerivAt (U (-j)) (-(Complex.I * ((-x : ℝ) : ℂ)) * P (-j) t -
      ((Pr * q : ℝ) : ℂ) * U (-j) t) t ∧
    HasDerivAt (V (-j)) (-(Complex.I * ((-y : ℝ) : ℂ)) * P (-j) t -
      ((Pr * q : ℝ) : ℂ) * V (-j) t) t ∧
    HasDerivAt (W (-j)) (-(Complex.I * ((-z : ℝ) : ℂ)) * P (-j) t -
      ((Pr * q : ℝ) : ℂ) * W (-j) t + ((Pr * Ra : ℝ) : ℂ) * T (-j) t) t ∧
    HasDerivAt (T (-j)) (W (-j) t - (q : ℂ) * T (-j) t) t ∧
    (-(q : ℂ)) * P (-j) t = Complex.I * ((Pr * Ra * -z : ℝ) : ℂ) * T (-j) t := by
    simpa only [hRj, neg_sq, q] using h (-j) t
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hMom (k : ℝ) (a b : ℂ) :
      conj (-(Complex.I * ((-k : ℝ) : ℂ)) * a - ((Pr * q : ℝ) : ℂ) * b) =
        -(Complex.I * (k : ℂ)) * conj a - ((Pr * q : ℝ) : ℂ) * conj b := by
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (C.hasFDerivAt.comp_hasDerivAt t h0.1).congr_deriv ?_
    exact hMom x (P (-j) t) (U (-j) t)
  · refine (C.hasFDerivAt.comp_hasDerivAt t h0.2.1).congr_deriv ?_
    exact hMom y (P (-j) t) (V (-j) t)
  · refine (C.hasFDerivAt.comp_hasDerivAt t h0.2.2.1).congr_deriv ?_
    change conj (_ + _) = _
    rw [map_add, hMom z]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  · refine (C.hasFDerivAt.comp_hasDerivAt t h0.2.2.2.1).congr_deriv ?_
    change conj (_ - _) = _
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    rfl
  · have hP := congrArg (starRingEnd ℂ) h0.2.2.2.2
    change (-(q : ℂ)) * conj (P (-j) t) = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * conj (T (-j) t)
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal] at hP
    push_cast at hP ⊢
    linear_combination hP

set_option maxHeartbeats 850000 in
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
  let R := rayleighTorusReflect (fun i : Fin 3 => decide (i = 2)) (G := ℤ)
  have hParity₀ (j : Fin 3 → ℤ) :
      U (R j) 0 = U j 0 ∧ V (R j) 0 = V j 0 ∧ -W (R j) 0 = W j 0 ∧ -T (R j) 0 = T j 0 := by
    obtain ⟨hu, hv, hw, hθ⟩ := hParity j
    exact ⟨hu, hv, by rw [hw, neg_neg], by rw [hθ, neg_neg]⟩
  have hParityAll := rayleigh_benard_spatial_cartesian_modes_unique step₁ step₂ Pr Ra
    (fun j t => U (R j) t) (fun j t => V (R j) t) (fun j t => -W (R j) t)
    (fun j t => -T (R j) t) (fun j t => P (R j) t) U V W T P hParity₀
    (rayleigh_benard_spatial_cartesian_modal_reflection step₁ step₂ Pr Ra U V W T P h) h
  have hReal₀ (j : Fin 3 → ℤ) :
      conj (U (-j) 0) = U j 0 ∧ conj (V (-j) 0) = V j 0 ∧
      conj (W (-j) 0) = W j 0 ∧ conj (T (-j) 0) = T j 0 := by
    obtain ⟨hu, hv, hw, hθ⟩ := hReal j
    simp [hu, hv, hw, hθ]
  have hRealAll := rayleigh_benard_spatial_cartesian_modes_unique step₁ step₂ Pr Ra
    (fun j t => conj (U (-j) t)) (fun j t => conj (V (-j) t))
    (fun j t => conj (W (-j) t)) (fun j t => conj (T (-j) t)) (fun j t => conj (P (-j) t))
    U V W T P hReal₀
    (rayleigh_benard_spatial_cartesian_modal_conjugation step₁ step₂ Pr Ra U V W T P h) h
  constructor
  · intro j t
    obtain ⟨hu, hv, hw, hθ⟩ := hParityAll j
    exact ⟨congrFun hu t, congrFun hv t,
      neg_eq_iff_eq_neg.mp (congrFun hw t), neg_eq_iff_eq_neg.mp (congrFun hθ t)⟩
  · intro j t
    obtain ⟨hu, hv, hw, hθ⟩ := hRealAll j
    exact ⟨by simpa using congrArg (starRingEnd ℂ) (congrFun hu t),
      by simpa using congrArg (starRingEnd ℂ) (congrFun hv t),
      by simpa using congrArg (starRingEnd ℂ) (congrFun hw t),
      by simpa using congrArg (starRingEnd ℂ) (congrFun hθ t)⟩

open scoped ComplexConjugate

/-- An odd vertical datum has zero middle Fourier coefficient on each
horizontal frequency of the reflected layer. -/
theorem rayleigh_benard_spatial_odd_zero_coefficient (f : SpatialLayer)
    (h : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))),
      f (rayleighTorusReflect (fun i : Fin 3 => decide (i = 2)) x) = -f x) :
    ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr f j = 0 := by
  intro j hj
  let mask : Fin 3 → Bool := fun i => decide (i = 2)
  have hParity := (rayleigh_mFourierBasis_parity_iff mask f (-1)).mpr
    (by simpa only [neg_one_mul] using h)
  have hFixed : rayleighTorusReflect mask j = j := by
    funext i
    by_cases hi : i = 2
    · subst i
      simp [mask, rayleighTorusReflect, hj]
    · simp [mask, rayleighTorusReflect, hi]
  have hEq := hParity j
  rw [hFixed, neg_one_mul] at hEq
  linear_combination hEq / 2

local notation "SpatialVolume" => Measure.pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "ReflectVertical" => rayleighTorusReflect (fun i : Fin 3 => decide (i = 2))

/-- Equality almost everywhere under reflection encodes the physical
boundary symmetry of a field on the doubled layer. -/
def RayleighSpatialPlateParity (f : SpatialLayer) (c : ℂ) : Prop :=
  ∀ᵐ x ∂SpatialVolume, f (ReflectVertical x) = c * f x

set_option maxHeartbeats 1200000 in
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
  let mask : Fin 3 → Bool := fun i => decide (i = 2)
  have ho (j : Fin 3 → ℤ) (hj : j 2 = 0) :
      mFourierBasis.repr w₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0 :=
    ⟨rayleigh_benard_spatial_odd_zero_coefficient w₀
        (by simpa only [RayleighSpatialPlateParity, neg_one_mul] using hParity.2.2.1) j hj,
      rayleigh_benard_spatial_odd_zero_coefficient θ₀
        (by simpa only [RayleighSpatialPlateParity, neg_one_mul] using hParity.2.2.2) j hj⟩
  obtain ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀, hOut, hODE⟩ :=
    rayleigh_benard_spatial_periodic_fourier_ivp step₁ step₂ Pr Ra hs₁ hs₂ hPr u₀ v₀ w₀ θ₀ ho hDiv
  have hU (t : ℝ≥0) (j : Fin 3 → ℤ) : mFourierBasis.repr (u t) j = U j t := (hOut t j).1
  have hV (t : ℝ≥0) (j : Fin 3 → ℤ) : mFourierBasis.repr (v t) j = V j t := (hOut t j).2.1
  have hW (t : ℝ≥0) (j : Fin 3 → ℤ) : mFourierBasis.repr (w t) j = W j t := (hOut t j).2.2.1
  have hT (t : ℝ≥0) (j : Fin 3 → ℤ) : mFourierBasis.repr (θ t) j = T j t := (hOut t j).2.2.2.1
  have hUInit (j : Fin 3 → ℤ) : U j 0 = mFourierBasis.repr u₀ j := by
    rw [← show mFourierBasis.repr (u 0) j = U j 0 from hU 0 j, hu₀]
  have hVInit (j : Fin 3 → ℤ) : V j 0 = mFourierBasis.repr v₀ j := by
    rw [← show mFourierBasis.repr (v 0) j = V j 0 from hV 0 j, hv₀]
  have hWInit (j : Fin 3 → ℤ) : W j 0 = mFourierBasis.repr w₀ j := by
    rw [← show mFourierBasis.repr (w 0) j = W j 0 from hW 0 j, hw₀]
  have hTInit (j : Fin 3 → ℤ) : T j 0 = mFourierBasis.repr θ₀ j := by
    rw [← show mFourierBasis.repr (θ 0) j = T j 0 from hT 0 j, hθ₀]
  have hParity₀ (j : Fin 3 → ℤ) :
      U (ReflectVertical j) 0 = U j 0 ∧ V (ReflectVertical j) 0 = V j 0 ∧
      W (ReflectVertical j) 0 = -W j 0 ∧ T (ReflectVertical j) 0 = -T j 0 := by
    simp only [hUInit, hVInit, hWInit, hTInit]
    exact ⟨by simpa only [one_mul] using (rayleigh_mFourierBasis_parity_iff mask u₀ 1).mpr hParity.1 j,
      by simpa only [one_mul] using (rayleigh_mFourierBasis_parity_iff mask v₀ 1).mpr hParity.2.1 j,
      by simpa only [neg_one_mul] using (rayleigh_mFourierBasis_parity_iff mask w₀ (-1)).mpr hParity.2.2.1 j,
      by simpa only [neg_one_mul] using (rayleigh_mFourierBasis_parity_iff mask θ₀ (-1)).mpr hParity.2.2.2 j⟩
  have hReal₀ (j : Fin 3 → ℤ) :
      U (-j) 0 = conj (U j 0) ∧ V (-j) 0 = conj (V j 0) ∧
      W (-j) 0 = conj (W j 0) ∧ T (-j) 0 = conj (T j 0) := by
    simp only [hUInit, hVInit, hWInit, hTInit]
    exact ⟨(rayleigh_mFourierBasis_reality_iff u₀).mpr hReal.1 j,
      (rayleigh_mFourierBasis_reality_iff v₀).mpr hReal.2.1 j,
      (rayleigh_mFourierBasis_reality_iff w₀).mpr hReal.2.2.1 j,
      (rayleigh_mFourierBasis_reality_iff θ₀).mpr hReal.2.2.2 j⟩
  obtain ⟨hPAll, hRAll⟩ := rayleigh_benard_spatial_cartesian_preserves_symmetries step₁ step₂ Pr Ra
    U V W T P hODE hParity₀ hReal₀
  refine ⟨u, v, w, θ, p, U, V, W, T, P, hu, hv, hw, hθ, hp, hu₀, hv₀, hw₀, hθ₀, hOut, hODE, ?_⟩
  intro t
  refine ⟨(rayleigh_mFourierBasis_parity_iff mask (u t) 1).mp ?_,
    (rayleigh_mFourierBasis_parity_iff mask (v t) 1).mp ?_,
    (rayleigh_mFourierBasis_parity_iff mask (w t) (-1)).mp ?_,
    (rayleigh_mFourierBasis_parity_iff mask (θ t) (-1)).mp ?_,
    (rayleigh_mFourierBasis_reality_iff (u t)).mp ?_,
    (rayleigh_mFourierBasis_reality_iff (v t)).mp ?_,
    (rayleigh_mFourierBasis_reality_iff (w t)).mp ?_,
    (rayleigh_mFourierBasis_reality_iff (θ t)).mp ?_⟩
  · intro j; simpa only [hU, one_mul] using (hPAll j t).1
  · intro j; simpa only [hV, one_mul] using (hPAll j t).2.1
  · intro j; simpa only [hW, neg_one_mul] using (hPAll j t).2.2.1
  · intro j; simpa only [hT, neg_one_mul] using (hPAll j t).2.2.2
  · intro j; simpa only [hU] using (hRAll j t).1
  · intro j; simpa only [hV] using (hRAll j t).2.1
  · intro j; simpa only [hW] using (hRAll j t).2.2.1
  · intro j; simpa only [hT] using (hRAll j t).2.2.2

end Coelestis.ContinuumMechanics
