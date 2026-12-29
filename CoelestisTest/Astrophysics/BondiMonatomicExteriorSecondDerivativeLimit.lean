import Coelestis.Astrophysics.BondiMonatomicExteriorSecondDerivativeLimit
import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-! AC-57 · The constructed branches witness the second radial derivative convergence
contract on the unbounded exterior interval [1,∞) for unit physical parameters. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ),
      (∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ)) ∧
      IsBondiMonatomicCriticalFlow p ρ₀ v₀ ∧
      TendstoUniformlyOn (fun γ r => (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r))
        (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r))
        (𝓝[<] (5 / 3 : ℝ)) (Ici 1) := by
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
  exact ⟨fun γ => (S γ).1, fun γ => (S γ).2, ρ₀, v₀, hS, hEnd,
    bondi_second_radial_derivatives_uniform_exterior_limit p _ _ ρ₀ v₀ hS hEnd 1 one_pos⟩

/-- Unit-parameter check of both second-derivative formulas at specified subsonic data. -/
example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    bondiSubsonicFieldSecondDerivatives p (5 / 3) 2 1 (1 / 2) 0 (-1 / 2) =
      (-1 / 2, 1) := by
  norm_num [bondiSubsonicFieldSecondDerivatives, bondiSoundSq]

end Coelestis.Astrophysics
