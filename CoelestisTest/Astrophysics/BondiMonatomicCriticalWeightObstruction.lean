import Coelestis.Astrophysics.BondiMonatomicCriticalWeightObstruction

/-! AC-54 · The constructed critical flows with unit physical parameters
realize both obstruction statements. Their submonatomic scaled speed
has the exact limit √2. -/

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
      (∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
        ∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |ρ γ r - ρ₀ r| ∧
          ε < (min r 1) ^ (1 / 2 : ℝ) * |v γ r - v₀ r|) ∧
      (∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
        (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (ρ γ) r - deriv ρ₀ r|) ∧
        (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |deriv (v γ) r - deriv v₀ r|)) := by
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
    bondi_physical_fields_critical_weight_obstruction p _ _ ρ₀ v₀ hS hEnd,
    bondi_radial_derivatives_critical_weight_obstruction p _ _ ρ₀ v₀ hS hEnd⟩

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ), IsBondiPolytropicCriticalFlow p (3 / 2) ρ v ∧
      Tendsto (fun r => r ^ (1 / 2 : ℝ) * v r) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  obtain ⟨S, hS⟩ := critical_exists p (3 / 2) (by norm_num) (by norm_num)
  refine ⟨S.1, S.2, hS, ?_⟩
  simpa [p] using (bondi_polytropic_critical_inner_physical_coefficients p (3 / 2)
    (by norm_num) (by norm_num) S.1 S.2 hS).2

end Coelestis.Astrophysics
