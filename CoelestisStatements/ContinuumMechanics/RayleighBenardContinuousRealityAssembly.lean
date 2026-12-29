import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousEquationAssembly

/-!
# FL-20 · Reality in the continuous horizontal layer

Conjugation of a field reverses both its continuous horizontal frequency and
its integer vertical frequency. The resulting Hermitian condition is equivalent
to reality in physical space for the mixed Plancherel representation.
-/

set_option autoImplicit false
open MeasureTheory AddCircle
open scoped ComplexConjugate ENNReal NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "Hμ" => (volume : Measure X)
local notation "Vμ" => (haarAddCircle (T := (2 : ℝ)))
local notation "V" => Lp ℂ 2 Vμ
local notation "Layer" => Lp (α := X) V 2
local notation "HF" => Lp.fourierTransformₗᵢ X V
local notation "VB" => (AddCircle.fourierBasis (T := (2 : ℝ)))

/-- The mixed Plancherel coefficients of a conjugate field are the conjugates
of the original coefficients with both frequencies reversed. -/
theorem rayleigh_continuous_layer_conj_coeff :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∀ f g : Layer,
      (∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, g x z = conj (f x z)) →
      ∀ᵐ ξ ∂Hμ, ∀ j : ℤ, (VB).repr (HF g ξ) j = conj ((VB).repr (HF f (-ξ)) (-j)) := by
  sorry

/-- Physical reality is equivalent to Hermitian symmetry of the mixed
continuous-horizontal and integer-vertical Plancherel coefficients. -/
theorem rayleigh_continuous_layer_real_iff :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∀ f : Layer,
      (∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (f x z).im = 0) ↔
      (∀ᵐ ξ ∂Hμ, ∀ j : ℤ, (VB).repr (HF f ξ) j = conj ((VB).repr (HF f (-ξ)) (-j))) := by
  sorry

/-- An actual continuous layer solution of the Fourier equations with real
initial velocity and temperature has real velocity, temperature and pressure
at positive times. -/
theorem rayleigh_continuous_fourier_evolution_real [Fact (0 < (2 : ℝ))] (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hv : RayleighContinuousFourierEvolution Pr Ra v F)
    (hReal : ∀ i : Fin 4, ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (v 0 i.castSucc x z).im = 0) :
    ∀ t : ℝ≥0, 0 < t → ∀ i : Fin 5, ∀ᵐ x ∂Hμ, ∀ᵐ z ∂Vμ, (v t i x z).im = 0 := by
  sorry

end Coelestis.ContinuumMechanics
