import Coelestis.Astrophysics.BondiMonatomicSecondDerivativeWeightObstruction

/-! AC-58 · Realize both second-derivative witnesses with unit physical parameters
and check the exact second derivatives of the two normalized inverse powers. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem critical_exists (p : BondiPhysicalParameters) (γ : ℝ)
    (h₁ : 1 < γ) (h₂ : γ < 5 / 3) :
    ∃ S : (ℝ → ℝ) × (ℝ → ℝ), IsBondiPolytropicCriticalFlow p γ S.1 S.2 := by
  obtain ⟨ρ, v, _, _, hFields, hFlux, hBern, _, hInside, hSonic, hOutside⟩ :=
    bondi_polytropic_classical_global_solution p γ h₁ h₂
  exact ⟨(ρ, v), fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩,
    hFlux, hBern, hInside, hSonic, hOutside⟩

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ),
      (∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ)) ∧
      IsBondiMonatomicCriticalFlow p ρ₀ v₀ ∧
      ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
        (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (ρ γ)) r ∧ DifferentiableAt ℝ (deriv ρ₀) r ∧
          ε < (min r 1) ^ (7 / 2 : ℝ) * |deriv (deriv (ρ γ)) r - deriv (deriv ρ₀) r|) ∧
        (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (v γ)) r ∧ DifferentiableAt ℝ (deriv v₀) r ∧
          ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (deriv (v γ)) r - deriv (deriv v₀) r|) := by
  classical
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  let S (γ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 1 < γ ∧ γ < 5 / 3 then Classical.choose (critical_exists p γ h.1 h.2) else (0, 0)
  have hS (γ : ℝ) (h₁ : 1 < γ) (h₂ : γ < 5 / 3) :
      IsBondiPolytropicCriticalFlow p γ (S γ).1 (S γ).2 := by
    have h : 1 < γ ∧ γ < 5 / 3 := ⟨h₁, h₂⟩
    simpa only [S, dite_eq_left h] using Classical.choose_spec (critical_exists p γ h₁ h₂)
  obtain ⟨ρ₀, v₀, hRho, hV, hFields, hFlux, hBern, _, _, _⟩ :=
    bondi_monatomic_classical_global_solution p
  have hEnd : IsBondiMonatomicCriticalFlow p ρ₀ v₀ := ⟨hRho, hV, hFields, hFlux, hBern⟩
  exact ⟨fun γ => (S γ).1, fun γ => (S γ).2, ρ₀, v₀, hS, hEnd,
    bondi_second_radial_derivatives_critical_weight_obstruction p _ _ ρ₀ v₀ hS hEnd⟩

private theorem inverse_power_second_at_one (a : ℝ) :
    deriv (deriv (fun r : ℝ => r ^ (-a))) 1 = a * (a + 1) := by
  have hFirst : deriv (fun r : ℝ => r ^ (-a)) =ᶠ[𝓝 1] fun r => -a * r ^ (-a - 1) := by
    filter_upwards [Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)] with r hr
    simpa only [id_eq, one_mul] using ((hasDerivAt_id' r).rpow_const (p := -a)
      (Or.inl hr.ne')).deriv
  have hSecond := (((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -a - 1)
    (Or.inl one_ne_zero)).const_mul (-a)).congr_of_eventuallyEq hFirst
  rw [hSecond.deriv]
  simp only [id_eq, Real.one_rpow, one_mul, mul_one]
  ring

/-- The endpoint density and speed powers give the coefficients 15/4 and 3/4
when their amplitudes and the evaluation radius are one. -/
example :
    deriv (deriv (fun r : ℝ => r ^ (-(3 / 2) : ℝ))) 1 = 15 / 4 ∧
    deriv (deriv (fun r : ℝ => r ^ (-(1 / 2) : ℝ))) 1 = 3 / 4 := by
  constructor
  · rw [inverse_power_second_at_one]
    norm_num
  · rw [inverse_power_second_at_one]
    norm_num

end Coelestis.Astrophysics
