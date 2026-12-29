import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# FL-20 · Physical horizontal and local-time weak equations

The actual L² layer velocity, temperature and pressure are paired with
horizontal Schwartz functions and individual signed vertical Fourier tests.
The time tests are C¹ on compact positive-time intervals and vanish at both
endpoints. Fourier differentiation, local product-space integrability and
Fubini transfer the Fourier momentum, heat, divergence and pressure
constraints to these physical-space tests. Horizontal tests may also vary
with time, with a time derivative in horizontal L¹. Completion to arbitrary
smooth spacetime tests on the layer and converse weak-to-Fourier uniqueness
are separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle FourierTransform
open scoped BigOperators ENNReal NNReal lp Topology FourierTransform LineDeriv Laplacian
open scoped SchwartzMap RealInnerProductSpace

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

/-- Scalar horizontal physical L² obtained by taking the normalized vertical
Fourier coefficient at each horizontal point. -/
noncomputable def rayleighLayerSlice (j : ℤ) :
    RayleighContinuousLayer →L[ℂ] Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency) :=
  let V := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let B := (AddCircle.fourierBasis (T := (2 : ℝ))).repr
  let E : V →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp B.toLinearIsometry.toContinuousLinearMap
  E.compLpL 2 volume


/-- Horizontal Schwartz tests, combined with a single normalized vertical
Fourier test on the reflected layer. -/
abbrev RayleighHorizontalTest := 𝓢(RayleighHorizontalFrequency, ℂ)

/-- The four adjoint Cartesian Boussinesq operators for a signed vertical
mode, acting on a horizontal test. Coordinates are velocity, temperature,
and pressure in the same order as the actual layer trajectory. -/
noncomputable def rayleighLayerAdjointTests (Pr Ra β : ℝ) (i : Fin 4)
    (φ : RayleighHorizontalTest) : Fin 5 → RayleighHorizontalTest :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := Δ φ - (β ^ 2 : ℂ) • φ
  ![![(Pr : ℂ) • d, 0, 0, 0, ∂_{e 0} φ],
    ![0, (Pr : ℂ) • d, 0, 0, ∂_{e 1} φ],
    ![0, 0, (Pr : ℂ) • d, (Pr * Ra : ℂ) • φ, (-(Complex.I * (β : ℂ))) • φ],
    ![0, 0, φ, d, 0]] i


/-- Pair the actual horizontal field in a signed vertical mode with a
horizontal Schwartz test, using the normalized vertical Fourier basis. -/
noncomputable def rayleighLayerPairing (j : ℤ) (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) : ℂ :=
  ∫ x : RayleighHorizontalFrequency, rayleighLayerSlice j u x * φ x


/-- Taking a vertical coefficient commutes with horizontal Plancherel. -/
theorem rayleigh_layer_slice_fourier (j : ℤ) (f : RayleighContinuousLayer) :
    (𝓕 (rayleighLayerSlice j f) : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) =ᵐ[volume] fun η => rayleighLayerCoefficient f η j := by
  sorry

set_option maxHeartbeats 1250000 in
/-- The actual Cartesian layer fields satisfy the spacetime weak momentum and
heat equations against an arbitrary horizontal Schwartz test, a signed
vertical Fourier test, and a local C¹ time test vanishing at the endpoints.
Finite sums of such separable tests follow by linearity. -/
theorem rayleigh_continuous_layer_weak_evolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (i : Fin 4) (φ : RayleighHorizontalTest)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (χ χ' : ℝ → ℂ)
    (hχ : ∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) (hχ' : ContinuousOn χ' (Set.Icc a b))
    (hχa : χ a = 0) (hχb : χ b = 0) :
    let β := (j : ℝ) * Real.pi
    ∫ t in a..b, χ' t * rayleighLayerPairing j (v t.toNNReal i.castSucc) φ +
      χ t * ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k) (rayleighLayerAdjointTests Pr Ra β i φ k) = 0 := by
  sorry

set_option maxHeartbeats 3500000 in
/-- The weak momentum and heat equations with a time-dependent horizontal
Schwartz test in any signed vertical Fourier mode. The time derivative is
taken in horizontal L¹ and is itself a continuous Schwartz family on the
test interval. -/
theorem rayleigh_continuous_layer_weak_moving_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (φ φ' : ℝ → RayleighHorizontalTest)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    let β := (j : ℝ) * Real.pi
    ∫ t in a..b, rayleighLayerPairing j (v t.toNNReal i.castSucc) (φ' t) +
      ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k)
        (rayleighLayerAdjointTests Pr Ra β i (φ t) k) = 0 := by
  sorry

set_option maxHeartbeats 800000 in
/-- Incompressibility and the pressure Poisson equation of the actual layer
trajectory, tested in physical horizontal space at each signed vertical
mode. -/
theorem rayleigh_continuous_layer_weak_constraints (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (φ : RayleighHorizontalTest) (t : ℝ≥0) (ht : 0 < t) :
    let β := (j : ℝ) * Real.pi
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    rayleighLayerPairing j (v t 0) (- ∂_{e 0} φ) +
      rayleighLayerPairing j (v t 1) (- ∂_{e 1} φ) +
        (Complex.I * (β : ℂ)) * rayleighLayerPairing j (v t 2) φ = 0 ∧
    rayleighLayerPairing j (v t 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
      (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (v t 3) φ := by
  sorry

end Coelestis.ContinuumMechanics
