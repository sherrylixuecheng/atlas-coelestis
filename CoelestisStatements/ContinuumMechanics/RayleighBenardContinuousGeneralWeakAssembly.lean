import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousWeakDensityAssembly

/-!
# FL-20 · Nonseparable weak tests on the continuous reflected layer

Finite signed vertical Fourier tests extend to a test whose vertical
profile can vary with horizontal position and time. The test class
records its actual spacetime derivative fields in layer L² and
compatibility with time-dependent horizontal Schwartz slices.
The weak identity uses the physical nested L² integral.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators lp

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν
local notation "Layer" => RayleighContinuousLayer

/-- A nonseparable layer test specified by its L² value, time derivative,
and five physical adjoint fields. The conjugate coefficients are moving
horizontal Schwartz tests. Their signed adjoints use the physical angular
frequency $j\pi$. -/
structure RayleighContinuousWeakTest (Pr Ra : ℝ) (i : Fin 4) (a b : ℝ) where
  value : ℝ → Layer
  timeDerivative : ℝ → Layer
  adjoint : ℝ → Fin 5 → Layer
  mode : ℤ → ℝ → RayleighHorizontalTest
  modeTimeDerivative : ℤ → ℝ → RayleighHorizontalTest
  continuousTimeDerivative : ContinuousOn timeDerivative (Icc a b)
  continuousAdjoint : ∀ k, ContinuousOn (fun t => adjoint t k) (Icc a b)
  continuousMode : ∀ j, ContinuousOn (mode j) (Icc a b)
  continuousModeTimeDerivative : ∀ j, ContinuousOn (modeTimeDerivative j) (Icc a b)
  hasModeTimeDerivative : ∀ j t, t ∈ Icc a b →
    HasDerivAt (fun s => (mode j s).toLp 1) ((modeTimeDerivative j t).toLp 1) t
  modeLeft : ∀ j, mode j a = 0
  modeRight : ∀ j, mode j b = 0
  valueMode : ∀ j t, t ∈ Icc a b →
    rayleighLayerSlice j (value t) =ᵐ[μH] fun x => starRingEnd ℂ (mode j t x)
  timeDerivativeMode : ∀ j t, t ∈ Icc a b →
    rayleighLayerSlice j (timeDerivative t) =ᵐ[μH] fun x => starRingEnd ℂ (modeTimeDerivative j t x)
  adjointMode : ∀ j t, t ∈ Icc a b → ∀ k,
    rayleighLayerSlice j (adjoint t k) =ᵐ[μH] fun x =>
      starRingEnd ℂ (rayleighLayerAdjointTests Pr Ra ((j : ℝ) * Real.pi) i (mode j t) k x)

/-- The Cartesian weak momentum and heat equations hold for every
layer test in the nonseparable class, in the actual physical L² inner
product integrated over the compact positive-time interval. -/
theorem rayleigh_continuous_layer_weak_nonseparable_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) :
    (∫ t in a..b, ⟪v t.toNNReal i.castSucc, ψ.timeDerivative t⟫_ℂ +
      ∑ k : Fin 5, ⟪v t.toNNReal k, ψ.adjoint t k⟫_ℂ) = 0 := by
  sorry

/-- The nonseparable test identity as iterated physical integrals. The
vertical measure is normalized Haar measure on the period-two layer and
the horizontal measure is Lebesgue measure. -/
theorem rayleigh_continuous_layer_weak_nonseparable_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) :
    (∫ t in a..b,
      (∫ x : X, ∫ z : AddCircle (2 : ℝ),
        starRingEnd ℂ (v t.toNNReal i.castSucc x z) * ψ.timeDerivative t x z ∂ν ∂μH) +
      ∑ k : Fin 5, ∫ x : X, ∫ z : AddCircle (2 : ℝ),
        starRingEnd ℂ (v t.toNNReal k x z) * ψ.adjoint t k x z ∂ν ∂μH) = 0 := by
  sorry

/-- For physical periodic vertical profiles that may vary arbitrarily
with the horizontal point, the first two actual vertical derivatives
have the corresponding angular-frequency multipliers in every signed
horizontal slice. -/
theorem rayleigh_layer_vertical_derivative_symbols
    (u u₁ u₂ : Layer) (f g h : X → C(AddCircle (2 : ℝ), ℂ))
    (hf : ∀ᵐ x ∂μH, u x = ContinuousMap.toLp 2 ν ℂ (f x))
    (hg : ∀ᵐ x ∂μH, u₁ x = ContinuousMap.toLp 2 ν ℂ (g x))
    (hh : ∀ᵐ x ∂μH, u₂ x = ContinuousMap.toLp 2 ν ℂ (h x))
    (hfg : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => f x (y : AddCircle (2 : ℝ))) (g x (z : AddCircle (2 : ℝ))) z)
    (hgh : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => g x (y : AddCircle (2 : ℝ))) (h x (z : AddCircle (2 : ℝ))) z)
    (j : ℤ) :
    let ω : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    (rayleighLayerSlice j u₁ =ᵐ[μH] fun x => ω * rayleighLayerSlice j u x) ∧
      (rayleighLayerSlice j u₂ =ᵐ[μH] fun x => ω^2 * rayleighLayerSlice j u x) := by
  sorry

end Coelestis.ContinuumMechanics
