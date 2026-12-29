import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousStabilityAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousRealityAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardCriticalWindow

/-!
# FL-20 · Real supercritical wavepacket in the Cartesian layer

A symmetric band of growing fundamental modes gives compatible real
velocity and temperature data on the infinite-horizontal doubled layer.
The actual Fourier Boussinesq flow attains these data, includes pressure,
and preserves a strict exponential lower bound on the physical
temperature norm. The proof uses the positive vertical sector.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator lp Topology ComplexConjugate

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "μ" => (volume : Measure X)
local notation "Ω" => RayleighContinuousFrequency
local notation "ν" => rayleighContinuousSpectralMeasure
local notation "Layer" => RayleighContinuousLayer

/-- Above onset, the actual Cartesian Fourier Boussinesq evolution on the
continuous-horizontal doubled layer attains real compatible initial data
and has a nonzero temperature component with a uniform exponential lower
bound. All five reconstructed physical components are real almost everywhere. -/
theorem rayleigh_continuous_real_supercritical_onset (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ δ > 0, ∃ (v₀ : Fin 4 → Layer) (v : ℝ≥0 → Fin 5 → Layer)
      (F : X → ℤ → ℝ → Fin 5 → ℂ),
      RayleighCompatibleLayerData v₀ ∧ RayleighContinuousFourierEvolution Pr Ra v F ∧
      (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧
      (∀ t : ℝ≥0, ∀ i : Fin 5, ∀ᵐ x ∂μ, ∀ᵐ z ∂(haarAddCircle (T := (2 : ℝ))), (v t i x z).im = 0) ∧
      v₀ 3 ≠ 0 ∧ ∀ t : ℝ≥0, Real.exp (δ * (t : ℝ)) * ‖v₀ 3‖ ≤ ‖v t 3‖ := by
  sorry

/-- At the continuous free–free threshold there is no nonzero square-integrable
neutral eigenvector of the longitudinal-temperature generator. In the angular
spectral convention, the only possible support lies on a horizontal circle
of Lebesgue measure zero. -/
theorem rayleigh_continuous_critical_active_kernel_trivial (Pr : ℝ) (hPr : 0 < Pr)
    (u : Lp (Fin 2 → ℂ) 2 rayleighContinuousSpectralMeasure)
    (hKernel : ∀ᵐ q ∂rayleighContinuousSpectralMeasure,
      (rayleighContinuousGenerator Pr (27 * Real.pi ^ 4 / 4) q).mulVec (u q) = 0) :
    u = 0 := by
  sorry

end Coelestis.ContinuumMechanics
