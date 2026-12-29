import Coelestis.ContinuumMechanics.RayleighBenardPlanarModes
import Coelestis.ContinuumMechanics.RayleighBenardTransverseHeat

/-!
# FL-20 · Three-dimensional horizontally uniform sector

Impermeability and incompressibility set the vertical velocity to zero in
the horizontal mean. Both tangential velocities then obey Neumann heat
evolution and the temperature obeys Dirichlet heat evolution. The pressure
gradient balances buoyancy. The independent scalar constructions assemble
these fields for arbitrary interval-square-integrable horizontal mean data.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace Coelestis.ContinuumMechanics

local notation "ShearL2" => Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
local notation "ThermalL2" => Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))

/-- The horizontal mean of an impermeable divergence-free velocity has zero
vertical component. -/
theorem rayleigh_benard_horizontal_mean_vertical_zero (w : ℝ → ℝ)
    (hCont : ContinuousOn w (Icc 0 1)) (hw₀ : w 0 = 0)
    (hDiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt w 0 z) :
    ∀ z ∈ Icc (0 : ℝ) 1, w z = 0 := by
  have hInterior : ∀ z ∈ interior (Icc (0 : ℝ) 1), HasDerivAt w 0 z := by
    simpa only [interior_Icc] using hDiv
  have hDiff : DifferentiableOn ℝ w (interior (Icc (0 : ℝ) 1)) :=
    fun z hz => (hInterior z hz).differentiableAt.differentiableWithinAt
  have hUp := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hCont hDiff
    (fun z hz => le_of_eq (hInterior z hz).deriv.symm)
  have hDown := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hCont hDiff
    (fun z hz => le_of_eq (hInterior z hz).deriv)
  intro z hz
  have hz₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact (le_antisymm (hDown hz₀ hz hz.1) (hUp hz₀ hz hz.1)).trans hw₀

/-- Construct both tangential velocities, temperature and hydrostatic pressure for
the entire horizontal mean. Each evolved scalar attains its data in interval `L²`.
The physical vertical velocity is zero. -/
theorem rayleigh_benard_horizontal_mean_ivp (Pr Ra : ℝ) (hPr : 0 < Pr)
    (f₁ f₂ : ShearL2) (θ₀ : ℝ → ℝ)
    (hInit : MemLp θ₀ 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ∃ (u₁ u₂ θ p : ℝ → ℝ → ℝ) (U₁ U₂ : ℝ≥0 → ShearL2) (T : ℝ≥0 → ThermalL2),
      Continuous U₁ ∧ Continuous U₂ ∧ Continuous T ∧
      U₁ 0 = f₁ ∧ U₂ 0 = f₂ ∧ T 0 = hInit.toLp θ₀ ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        U₁ t =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₁ t ∧
        U₂ t =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₂ t ∧
        T t =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] θ t) ∧
      ∀ t > 0,
        deriv (u₁ t) 0 = 0 ∧ deriv (u₁ t) 1 = 0 ∧
        deriv (u₂ t) 0 = 0 ∧ deriv (u₂ t) 1 = 0 ∧ θ t 0 = 0 ∧ θ t 1 = 0 ∧
        ∀ z, DifferentiableAt ℝ (u₁ t) z ∧ DifferentiableAt ℝ (deriv (u₁ t)) z ∧
          DifferentiableAt ℝ (u₂ t) z ∧ DifferentiableAt ℝ (deriv (u₂ t)) z ∧
          DifferentiableAt ℝ (θ t) z ∧ DifferentiableAt ℝ (deriv (θ t)) z ∧
          HasDerivAt (fun s => u₁ s z) (Pr * deriv (deriv (u₁ t)) z) t ∧
          HasDerivAt (fun s => u₂ s z) (Pr * deriv (deriv (u₂ t)) z) t ∧
          HasDerivAt (fun s => θ s z) (deriv (deriv (θ t)) z) t ∧
          HasDerivAt (p t) (Pr * Ra * θ t z) z := by
  obtain ⟨u₁, U₁, hU₁, hU₁₀, _, hTrace₁, _, _, _, _, _, hHeat₁, hPlate₁⟩ :=
    rayleigh_benard_transverse_heat Pr 0 hPr le_rfl f₁
  obtain ⟨u₂, U₂, hU₂, hU₂₀, _, hTrace₂, _, _, _, _, _, hHeat₂, hPlate₂⟩ :=
    rayleigh_benard_transverse_heat Pr 0 hPr le_rfl f₂
  obtain ⟨θ, p, T, _, hThermalD, hThermalPDE, hThermalPlate, hT, hThermalTrace, hT₀⟩ :=
    rayleigh_benard_horizontal_mean_thermal_ivp Pr Ra θ₀ hInit
  refine ⟨u₁, u₂, θ, p, U₁, U₂, T, hU₁, hU₂, hT, hU₁₀, hU₂₀, hT₀,
    fun t ht => ⟨hTrace₁ t ht, hTrace₂ t ht, hThermalTrace t ht⟩, ?_⟩
  intro t ht
  obtain ⟨h₁₀, h₁₁⟩ := hPlate₁ t ht
  obtain ⟨h₂₀, h₂₁⟩ := hPlate₂ t ht
  obtain ⟨hθ₀, hθ₁⟩ := hThermalPlate t ht
  refine ⟨h₁₀, h₁₁, h₂₀, h₂₁, hθ₀, hθ₁, ?_⟩
  intro z
  obtain ⟨h₁z, h₁zz, h₁t⟩ := hHeat₁ t ht z
  obtain ⟨h₂z, h₂zz, h₂t⟩ := hHeat₂ t ht z
  obtain ⟨hθz, hθzz, hθt, hpz⟩ := hThermalD t ht z
  have hθt' := hθt.hasDerivAt
  rw [hThermalPDE t ht z] at hθt'
  exact ⟨h₁z, h₁zz, h₂z, h₂zz, hθz, hθzz, by simpa using h₁t, by simpa using h₂t,
    hθt', hpz⟩

end Coelestis.ContinuumMechanics
