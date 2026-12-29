import Coelestis.Astrophysics.BondiMonatomicExteriorDerivativeLimit
import Coelestis.Astrophysics.BondiMonatomicDerivativeLimit
import Coelestis.Astrophysics.BondiMonatomicClassicalGlobal
import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-! AC-51 · The constructed branches witness the radial derivative convergence
contract on the exterior half-line [1,∞) for unit physical parameters. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ),
      (∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ)) ∧
      IsBondiMonatomicCriticalFlow p ρ₀ v₀ ∧
      TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
        (fun r => (deriv ρ₀ r, deriv v₀ r))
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
    bondi_radial_derivatives_uniform_exterior_limit p _ _ ρ₀ v₀ hS hEnd 1 one_pos⟩

-- For unit sound speed, density and radial scales, the subsonic
-- state with speed 1/2 has both algebraic wind derivatives equal to -2/3.
example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    bondiSubsonicFieldDerivatives p (5 / 3) 1 1 (1 / 2) = ((-2 / 3 : ℝ), (-2 / 3 : ℝ)) := by
  norm_num [bondiSubsonicFieldDerivatives, bondiSoundSq, Real.one_rpow]

end Coelestis.Astrophysics
