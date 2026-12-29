import Coelestis.Astrophysics.BondiMonatomicGlobalLimit
import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-! AC-48 · The constructed branches witness the physical convergence
contract for unit physical parameters, on the whole exterior and with the
truncated weights r² and r on the positive axis. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ),
      (∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ)) ∧
      IsBondiMonatomicCriticalFlow p ρ₀ v₀ ∧
      TendstoUniformlyOn (fun γ r => (ρ γ r, v γ r)) (fun r => (ρ₀ r, v₀ r))
        (𝓝[<] (5 / 3 : ℝ)) (Ici 1) ∧
      TendstoUniformlyOn
        (fun γ r => ((min r 1) ^ 2 * ρ γ r, min r 1 * v γ r))
        (fun r => ((min r 1) ^ 2 * ρ₀ r, min r 1 * v₀ r))
        (𝓝[<] (5 / 3 : ℝ)) (Ioi 0) := by
  classical
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  have hFamily (γ : ℝ) (h : 1 < γ ∧ γ < 5 / 3) :
      ∃ S : (ℝ → ℝ) × (ℝ → ℝ), IsBondiPolytropicCriticalFlow p γ S.1 S.2 := by
    obtain ⟨ρ, v, _, _, hFields, hFlux, hBern, _, hInside, hSonic, hOutside⟩ :=
      bondi_polytropic_classical_global_solution p γ h.1 h.2
    exact ⟨(ρ, v), fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩,
      hFlux, hBern, hInside, hSonic, hOutside⟩
  let S (γ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 1 < γ ∧ γ < 5 / 3 then Classical.choose (hFamily γ h) else (0, 0)
  have hS (γ : ℝ) (h₁ : 1 < γ) (h₂ : γ < 5 / 3) :
      IsBondiPolytropicCriticalFlow p γ (S γ).1 (S γ).2 := by
    have h : 1 < γ ∧ γ < 5 / 3 := ⟨h₁, h₂⟩
    simpa only [S, dite_eq_left h] using Classical.choose_spec (hFamily γ h)
  obtain ⟨ρ₀, v₀, hRho, hV, hFields, hFlux, hBern, _, _, _⟩ :=
    bondi_monatomic_classical_global_solution p
  have hEnd : IsBondiMonatomicCriticalFlow p ρ₀ v₀ := ⟨hRho, hV, hFields, hFlux, hBern⟩
  refine ⟨fun γ => (S γ).1, fun γ => (S γ).2, ρ₀, v₀, hS, hEnd,
    bondi_physical_fields_uniform_exterior_limit p _ _ ρ₀ v₀ hS hEnd 1 one_pos, ?_⟩
  simpa only [Real.rpow_two, Real.rpow_one] using
    bondi_physical_fields_uniform_weighted_limit p _ _ ρ₀ v₀ hS hEnd 2 1
      (by norm_num) (by norm_num)

/-- At radius 2 the truncated density and speed weights both equal one. -/
example : ((min (2 : ℝ) 1) ^ (2 : ℝ), (min (2 : ℝ) 1) ^ (1 : ℝ)) = (1, 1) := by
  norm_num [Real.rpow_two, Real.rpow_one]

/-- At radius 1/2 the unit fixture weights are exactly 1/4 and 1/2. -/
example : ((min (1 / 2 : ℝ) 1) ^ (2 : ℝ), (min (1 / 2 : ℝ) 1) ^ (1 : ℝ)) = (1 / 4, 1 / 2) := by
  norm_num [Real.rpow_two, Real.rpow_one]

end Coelestis.Astrophysics
