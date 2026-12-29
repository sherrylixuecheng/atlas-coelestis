import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousGeneralWeakAssembly
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# FL-20 · Smooth periodic tests for the continuous weak layer problem

Tests are smooth horizontal Schwartz profiles taking values in continuous
functions of the period-two vertical coordinate. They are supported in a
compact horizontal set and an open positive-time interval. Time
differentiation in horizontal L¹ and the first two vertical derivatives are
specified by corresponding profiles. The bounded vertical coefficient map
commutes with time differentiation and horizontal derivatives.
-/

set_option autoImplicit false
open MeasureTheory Set Filter LineDeriv
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators lp SchwartzMap Laplacian LineDeriv Distributions

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν
local notation "Layer" => RayleighContinuousLayer

/-- Horizontal Schwartz profiles with continuous period-two vertical values. -/
abbrev RayleighPeriodicTestProfile := 𝓢(X, C(Circle₂, ℂ))

/-- A compact-time, uniformly horizontally compact test in the smooth
periodic profile class. The derivative families encode actual derivatives
in the indicated coordinates. Horizontal smoothness and rapid-decay
seminorm continuity use Mathlib's Schwartz topology. -/
structure RayleighSmoothPeriodicTest (a b : ℝ) where
  profile : ℝ → RayleighPeriodicTestProfile
  timeDerivative : ℝ → RayleighPeriodicTestProfile
  verticalDerivative : ℝ → RayleighPeriodicTestProfile
  verticalSecondDerivative : ℝ → RayleighPeriodicTestProfile
  compactSupport : ∃ K : Set X, IsCompact K ∧ ∀ t x, t ∉ Ioo a b ∨ x ∉ K → profile t x = 0
  continuousProfile : ContinuousOn profile (Icc a b)
  continuousTimeDerivative : ContinuousOn timeDerivative (Icc a b)
  continuousVerticalDerivative : ContinuousOn verticalDerivative (Icc a b)
  continuousVerticalSecondDerivative : ContinuousOn verticalSecondDerivative (Icc a b)
  hasTimeDerivative : ∀ t ∈ Icc a b,
    HasDerivAt (fun s => (profile s).toLp 1) ((timeDerivative t).toLp 1) t
  hasVerticalDerivative : ∀ t x (z : ℝ),
    HasDerivAt (fun y : ℝ => profile t x (y : Circle₂)) (verticalDerivative t x (z : Circle₂)) z
  hasVerticalSecondDerivative : ∀ t x (z : ℝ),
    HasDerivAt (fun y : ℝ => verticalDerivative t x (y : Circle₂))
      (verticalSecondDerivative t x (z : Circle₂)) z

/-- The actual L² layer field represented by a periodic Schwartz profile. -/
noncomputable def rayleighPeriodicProfileLayer : RayleighPeriodicTestProfile →L[ℝ] Layer :=
  (SchwartzMap.toLpCLM (E := X) ℝ Vertical 2 μH).comp
    (SchwartzMap.postcompCLM ((ContinuousMap.toLp 2 ν ℂ).restrictScalars ℝ))

/-- The conjugated signed circle coefficient as a bounded real-linear map. -/
noncomputable def rayleighPeriodicCoefficientCLM (j : ℤ) : C(Circle₂, ℂ) →L[ℝ] ℂ :=
  Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.comp
    ((((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr.toLinearIsometry.toContinuousLinearMap).comp
        (ContinuousMap.toLp 2 ν ℂ)).restrictScalars ℝ)

/-- Horizontal Schwartz test obtained by taking the conjugate of one signed
vertical Haar Fourier coefficient. -/
noncomputable def rayleighPeriodicProfileMode (j : ℤ) :
    RayleighPeriodicTestProfile →L[ℝ] RayleighHorizontalTest :=
  SchwartzMap.postcompCLM (rayleighPeriodicCoefficientCLM j)

/-- The bounded profile-mode projection is the literal circle integral. -/
theorem rayleigh_periodic_profile_mode_apply (j : ℤ) (p : RayleighPeriodicTestProfile) (x : X) :
    rayleighPeriodicProfileMode j p x =
      starRingEnd ℂ (AddCircle.fourierCoeff (p x) j) := by
  sorry

/-- Coefficients of the actual L² layer are the Schwartz test coefficients.
The conjugation matches the physical pairing convention. -/
theorem rayleigh_periodic_profile_layer_mode (j : ℤ) (p : RayleighPeriodicTestProfile) :
    rayleighLayerSlice j (rayleighPeriodicProfileLayer p) =ᵐ[μH] fun x =>
      starRingEnd ℂ (rayleighPeriodicProfileMode j p x) := by
  sorry

/-- Horizontal L¹ time differentiation commutes with the vertical circle
coefficient. -/
theorem rayleigh_periodic_profile_mode_hasDerivAt (j : ℤ)
    (p q : ℝ → RayleighPeriodicTestProfile) (t : ℝ)
    (hDeriv : HasDerivAt (fun s => (p s).toLp 1) ((q t).toLp 1) t) :
    HasDerivAt (fun s => (rayleighPeriodicProfileMode j (p s)).toLp 1)
      ((rayleighPeriodicProfileMode j (q t)).toLp 1) t := by
  sorry

/-- Horizontal directional differentiation commutes with the vertical
coefficient projection. -/
theorem rayleigh_periodic_profile_mode_lineDeriv (j : ℤ) (d : X) (p : RayleighPeriodicTestProfile) :
    rayleighPeriodicProfileMode j (∂_{d} p) = ∂_{d} (rayleighPeriodicProfileMode j p) := by
  sorry

/-- The physical horizontal Laplacian commutes with the vertical coefficient. -/
theorem rayleigh_periodic_profile_mode_laplacian (j : ℤ) (p : RayleighPeriodicTestProfile) :
    rayleighPeriodicProfileMode j (Δ p) = Δ (rayleighPeriodicProfileMode j p) := by
  sorry

/-- Physical adjoint fields formed directly from horizontal and vertical
derivatives of the periodic profile. The pressure slot receives the vertical
derivative when the tested momentum component is vertical. -/
noncomputable def rayleighPeriodicProfileAdjoint (Pr Ra : ℝ) (i : Fin 4)
    (p pz pzz : RayleighPeriodicTestProfile) : Fin 5 → RayleighPeriodicTestProfile :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := Δ p + pzz
  ![![Pr • d, 0, 0, 0, ∂_{e 0} p],
    ![0, Pr • d, 0, 0, ∂_{e 1} p],
    ![0, 0, Pr • d, (Pr * Ra) • p, pz],
    ![0, 0, p, d, 0]] i

/-- Smooth periodic Schwartz profiles with compact time and uniform compact
horizontal support give a nonseparable weak test. The value, time derivative,
and adjoint fields are the physical layer L² profiles, and the signed modes
are their actual circle Fourier coefficients. -/
theorem rayleigh_smooth_periodic_test_admissible (Pr Ra : ℝ) (i : Fin 4) (a b : ℝ)
    (p : RayleighSmoothPeriodicTest a b) :
    ∃ ψ : RayleighContinuousWeakTest Pr Ra i a b,
      (∀ t, ψ.value t = rayleighPeriodicProfileLayer (p.profile t)) ∧
      (∀ t, ψ.timeDerivative t = rayleighPeriodicProfileLayer (p.timeDerivative t)) ∧
      (∀ t k, ψ.adjoint t k = rayleighPeriodicProfileLayer
        (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
          (p.verticalSecondDerivative t) k)) := by
  sorry

/-- The actual Cartesian weak equations hold in physical spacetime integrals
against any compact test in the smooth periodic profile class. -/
theorem rayleigh_continuous_layer_weak_smooth_periodic_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (p : RayleighSmoothPeriodicTest a b) :
    (∫ t in a..b,
      (∫ x : X, ∫ z : Circle₂,
        starRingEnd ℂ (v t.toNNReal i.castSucc x z) * rayleighPeriodicProfileLayer (p.timeDerivative t) x z ∂ν ∂μH) +
      ∑ k : Fin 5, ∫ x : X, ∫ z : Circle₂,
        starRingEnd ℂ (v t.toNNReal k x z) * rayleighPeriodicProfileLayer
          (rayleighPeriodicProfileAdjoint Pr Ra i (p.profile t) (p.verticalDerivative t)
            (p.verticalSecondDerivative t) k) x z ∂ν ∂μH) = 0 := by
  sorry

/-- A smooth horizontal compactly supported function has its usual
continuous inclusion into the Schwartz profile space. Its topology on
each fixed compact support controls the Schwartz seminorms. -/
theorem rayleigh_compact_profile_to_schwartz_exists (K : TopologicalSpace.Compacts X) :
    ∃ L : 𝓓_{K}(X, C(Circle₂, ℂ)) →L[ℝ] RayleighPeriodicTestProfile,
      ∀ f x, L f x = f x := by
  sorry

/-- Continuous curves in the fixed-horizontal-compact smooth test space
supply the four Schwartz-continuous profiles. The time derivative is
checked in physical horizontal L¹ before taking any vertical coefficient. -/
theorem rayleigh_smooth_periodic_test_of_fixed_support (K : TopologicalSpace.Compacts X)
    (L : 𝓓_{K}(X, C(Circle₂, ℂ)) →L[ℝ] RayleighPeriodicTestProfile)
    (hL : ∀ f x, L f x = f x)
    (a b : ℝ) (p pt pz pzz : ℝ → 𝓓_{K}(X, C(Circle₂, ℂ)))
    (hp : ContinuousOn p (Icc a b)) (hpt : ContinuousOn pt (Icc a b))
    (hpz : ContinuousOn pz (Icc a b)) (hpzz : ContinuousOn pzz (Icc a b))
    (hTimeSupport : ∀ t, t ∉ Ioo a b → p t = 0)
    (hTime : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (L (p s)).toLp 1)
        ((L (pt t)).toLp 1) t)
    (hVert : ∀ t x (z : ℝ), HasDerivAt (fun y : ℝ => p t x (y : Circle₂)) (pz t x (z : Circle₂)) z)
    (hVert₂ : ∀ t x (z : ℝ), HasDerivAt (fun y : ℝ => pz t x (y : Circle₂))
      (pzz t x (z : Circle₂)) z) :
    ∃ q : RayleighSmoothPeriodicTest a b,
      (∀ t, q.profile t = L (p t)) ∧
      (∀ t, q.timeDerivative t = L (pt t)) ∧
      (∀ t, q.verticalDerivative t = L (pz t)) ∧
      (∀ t, q.verticalSecondDerivative t = L (pzz t)) := by
  sorry

end Coelestis.ContinuumMechanics
