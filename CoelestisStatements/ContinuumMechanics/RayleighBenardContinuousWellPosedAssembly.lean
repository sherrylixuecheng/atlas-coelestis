import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousWeakUniquenessAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousTraceAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousRealityAssembly

/-!
# FL-20 · Well-posedness on the continuous horizontal layer

For positive Prandtl number and compatible real Cartesian (L^2) initial
velocity and temperature, the reflected free-plate layer has a strongly
continuous physical weak solution. Its Fourier evolution, reality, and
positive-time plate traces all describe the same trajectory. The determining
weak equations include the pressure Poisson equation in the horizontal
Lebesgue (L^2) class. They give uniqueness among all continuous weak
trajectories with those initial velocity and temperature fields, including
their pressure component.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "μ" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => (AddCircle.haarAddCircle (T := (2 : ℝ)))

/-- The continuous horizontal linear Boussinesq problem with free-slip,
isothermal plates is well-posed for compatible real Cartesian (L^2)
initial data. The Fourier witness and the positive-time physical plate
representatives belong to the unique strongly continuous weak trajectory. -/
theorem rayleigh_continuous_real_layer_well_posed [Fact (0 < (2 : ℝ))]
    (Pr Ra : ℝ) (hPr : 0 < Pr) (v₀ : Fin 4 → RayleighContinuousLayer)
    (hComp : RayleighCompatibleLayerData v₀)
    (hReal : ∀ i : Fin 4, ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, (v₀ i x z).im = 0) :
    ∃ (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer) (F : X → ℤ → ℝ → Fin 5 → ℂ),
      RayleighContinuousWeakEvolution Pr Ra v ∧
      (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧
      RayleighContinuousFourierEvolution Pr Ra v F ∧
      (∀ (t : ℝ≥0), 0 < t → ∀ i : Fin 5, ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, (v t i x z).im = 0) ∧
      (∀ (t : ℝ≥0), 0 < t → ∀ i : Fin 5,
        ∃ (u : X → Circle₂ → ℂ) (D : X → ℝ → ℂ),
          Continuous (fun w : X × Circle₂ => u w.1 w.2) ∧
          Continuous (fun w : X × ℝ => D w.1 w.2) ∧
          (∀ᵐ x ∂μ, ∀ᵐ z ∂ν, v t i x z = u x z) ∧
          (∀ x z, HasDerivAt (fun y : ℝ => u x (y : Circle₂)) (D x z) z) ∧
          (∀ x, if i = 2 ∨ i = 3 then u x (0 : ℝ) = 0 ∧ u x (1 : ℝ) = 0
            else D x 0 = 0 ∧ D x 1 = 0)) ∧
      (∀ w : ℝ≥0 → Fin 5 → RayleighContinuousLayer,
        RayleighContinuousWeakEvolution Pr Ra w →
        (∀ i : Fin 4, w 0 i.castSucc = v₀ i) → w = v) := by
  sorry

end Coelestis.ContinuumMechanics
