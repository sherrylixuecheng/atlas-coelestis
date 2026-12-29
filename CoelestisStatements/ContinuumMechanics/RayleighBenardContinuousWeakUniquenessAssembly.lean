import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousWeakAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# FL-20 · Uniqueness of the continuous physical weak evolution

On the reflected layer with a continuous horizontal plane, the weak
momentum and heat equations are tested against signed vertical Fourier
modes, horizontal Schwartz functions and local endpoint-vanishing time
tests. The class also requires continuous Cartesian (L^2) fields and the
weak divergence and pressure Poisson equations.

Horizontal Fourier transfer gives the pressure constraint almost
everywhere. Testing with a smooth horizontal frequency cutoff gives a
weak time equation with a bounded Cartesian coefficient generator. A
total family of linear tests recovers the strong time equation, and
exhausting the cutoffs gives uniqueness in physical (L^2). With compatible
data and nonnegative Prandtl number, the constructed Fourier solution
therefore supplies a Fourier witness for every such weak trajectory.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv Laplacian ENNReal NNReal ContDiff Interval

namespace Coelestis.ContinuumMechanics

/-- A weak time equation tested by a total family of continuous linear
functionals implies the strong time equation at every positive time. -/
theorem rayleigh_strong_time_equation_of_weak
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u g : ℝ → E) (hu : Continuous u) (hg : Continuous g)
    (tests : Set (E →L[ℝ] ℝ))
    (hTotal : ∀ x : E, (∀ L ∈ tests, L x = 0) → x = 0)
    (hWeak : ∀ L ∈ tests, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, χ' t * L (u t) + χ t * L (g t)) = 0) :
    ∀ t > 0, HasDerivAt u (g t) t := by
  sorry


/-- A bounded linear generator and the initial value determine any continuous
trajectory satisfying its weak time equation against a total test family. -/
theorem rayleigh_bounded_weak_time_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (u v : ℝ → E) (hu : Continuous u) (hv : Continuous v)
    (tests : Set (E →L[ℝ] ℝ))
    (hTotal : ∀ x : E, (∀ L ∈ tests, L x = 0) → x = 0)
    (hWeak : ∀ w ∈ ({u, v} : Set (ℝ → E)), ∀ L ∈ tests, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, χ' t * L (w t) + χ t * L (A (w t))) = 0)
    (hInit : u 0 = v 0) : Set.EqOn u v (Set.Ici 0) := by
  sorry

variable [Fact (0 < (2 : ℝ))]

/-- The physical weak divergence and pressure Poisson equations determine
their mixed Fourier constraints at almost every horizontal frequency of
each signed vertical mode. No spectral evolution witness is assumed. -/
theorem rayleigh_continuous_fourier_constraints_of_weak (Pr Ra : ℝ)
    (u : Fin 5 → RayleighContinuousLayer) (j : ℤ)
    (hWeak : ∀ φ : RayleighHorizontalTest,
      let β := (j : ℝ) * Real.pi
      let e := EuclideanSpace.basisFun (Fin 2) ℝ
      rayleighLayerPairing j (u 0) (- ∂_{e 0} φ) +
        rayleighLayerPairing j (u 1) (- ∂_{e 1} φ) +
          (Complex.I * (β : ℂ)) * rayleighLayerPairing j (u 2) φ = 0 ∧
      rayleighLayerPairing j (u 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
        (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (u 3) φ) :
    ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
      let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      let β := (j : ℝ) * Real.pi
      let q := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
      (ξ 0 : ℂ) * rayleighLayerCoefficient (u 0) η j +
        (ξ 1 : ℂ) * rayleighLayerCoefficient (u 1) η j +
          (β : ℂ) * rayleighLayerCoefficient (u 2) η j = 0 ∧
      -(q : ℂ) * rayleighLayerCoefficient (u 4) η j =
        Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * rayleighLayerCoefficient (u 3) η j := by
  sorry

/-- Horizontal spectral (L^2) for each of the four dynamic Cartesian
coefficients. -/
abbrev RayleighBandState :=
  Fin 4 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)

/-- A matrix of essentially bounded symbols acts continuously on the
four horizontal (L^2) coefficients. -/
noncomputable def rayleighBandGenerator
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency)) :
    RayleighBandState →L[ℂ] RayleighBandState :=
  ContinuousLinearMap.pi fun i =>
    ∑ k : Fin 4,
      ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (K i k)).comp
        (ContinuousLinearMap.proj k)

/-- The bounded band generator acts by the stated pointwise multiplier. -/
theorem rayleigh_band_generator_ae
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency))
    (c : RayleighBandState) (i : Fin 4) :
    (rayleighBandGenerator K c i : RayleighHorizontalFrequency → ℂ) =ᵐ[volume]
      fun η => ∑ k : Fin 4, K i k η * c k η := by
  sorry

/-- An ordinary bilinear Schwartz pairing with an individual horizontal
spectral component. -/
noncomputable def rayleighBandTest (i : Fin 4) (g : RayleighHorizontalTest) :
    RayleighBandState →L[ℂ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (g.toLp 2)).comp
    (ContinuousLinearMap.proj i)

/-- The coefficient test is the integral of the Schwartz factor times
the selected coefficient. -/
theorem rayleigh_band_test_apply (i : Fin 4) (g : RayleighHorizontalTest)
    (c : RayleighBandState) :
    rayleighBandTest i g c = ∫ η, g η * c i η := by
  sorry

/-- On a bounded band, equality of initial coefficients gives uniqueness
when the coefficient equation is tested with horizontal Schwartz tests. -/
theorem rayleigh_band_weak_uniqueness
    (K : Fin 4 → Fin 4 → Lp ℂ ⊤ (volume : Measure RayleighHorizontalFrequency))
    (u v : ℝ → RayleighBandState) (hu : Continuous u) (hv : Continuous v)
    (hWeak : ∀ w ∈ ({u, v} : Set (ℝ → RayleighBandState)),
      ∀ i : Fin 4, ∀ g : RayleighHorizontalTest, ∀ a b : ℝ, 0 < a → a < b →
      ∀ χ χ' : ℝ → ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
        ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
        (∫ t in a..b, (χ' t : ℂ) * rayleighBandTest i g (w t) +
          (χ t : ℂ) * rayleighBandTest i g (rayleighBandGenerator K (w t))) = 0)
    (hInit : u 0 = v 0) : Set.EqOn u v (Set.Ici 0) := by
  sorry


/-- Continuous physical (L^2) solutions of the linear layer equations
tested with signed vertical modes, horizontal Schwartz functions and
local endpoint-vanishing time tests. Pressure and its weak Poisson
equation are included. -/
def RayleighContinuousWeakEvolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) : Prop :=
  Continuous v ∧
  (∀ (j : ℤ) (i : Fin 4) (φ : RayleighHorizontalTest)
    (a b : ℝ), 0 < a → a < b →
    ∀ χ χ' : ℝ → ℂ,
      (∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) →
      ContinuousOn χ' (Set.Icc a b) → χ a = 0 → χ b = 0 →
      let β := (j : ℝ) * Real.pi
      (∫ t in a..b, χ' t * rayleighLayerPairing j (v t.toNNReal i.castSucc) φ +
        χ t * ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k)
          (rayleighLayerAdjointTests Pr Ra β i φ k)) = 0) ∧
  ∀ (t : ℝ≥0), 0 < t → ∀ (j : ℤ) (φ : RayleighHorizontalTest),
    let β := (j : ℝ) * Real.pi
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    rayleighLayerPairing j (v t 0) (- ∂_{e 0} φ) +
      rayleighLayerPairing j (v t 1) (- ∂_{e 1} φ) +
        (Complex.I * (β : ℂ)) * rayleighLayerPairing j (v t 2) φ = 0 ∧
    rayleighLayerPairing j (v t 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
      (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (v t 3) φ

/-- The actual Fourier trajectories belong to the physical weak class. -/
theorem rayleigh_continuous_weak_evolution_of_fourier (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F) :
    RayleighContinuousWeakEvolution Pr Ra v := by
  sorry


/-- Two continuous physical weak solutions with the same initial state
have identical velocity and temperature, and identical pressure at positive
times. The proof applies bounded-generator uniqueness after smooth
horizontal localization and exhausts the horizontal frequencies. -/
theorem rayleigh_continuous_layer_weak_unique (Pr Ra : ℝ)
    (v w : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (hw : RayleighContinuousWeakEvolution Pr Ra w)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = w 0 i.castSucc) :
    (∀ (t : ℝ≥0) (i : Fin 4), v t i.castSucc = w t i.castSucc) ∧
      (∀ t : ℝ≥0, 0 < t → v t 4 = w t 4) := by
  sorry


/-- A continuous physical weak trajectory with compatible initial data
has an all-frequency Fourier evolution witness. -/
theorem rayleigh_continuous_fourier_evolution_of_weak
    (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (hv : RayleighContinuousWeakEvolution Pr Ra v)
    (hComp : RayleighCompatibleLayerData (fun i : Fin 4 => v 0 i.castSucc)) :
    ∃ F, RayleighContinuousFourierEvolution Pr Ra v F := by
  sorry

end Coelestis.ContinuumMechanics
