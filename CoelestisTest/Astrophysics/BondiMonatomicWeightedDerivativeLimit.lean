import Coelestis.Astrophysics.BondiMonatomicWeightedDerivativeLimit
import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-! AC-50 · The constructed branches witness weighted radial derivative
convergence with density exponent 3 and speed exponent 2. The sonic Mach
slope has the known value −1/2 at γ = 3/2. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ),
      (∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ)) ∧
      IsBondiMonatomicCriticalFlow p ρ₀ v₀ ∧
      TendstoUniformlyOn
        (fun γ r => ((min r 1) ^ (3 : ℝ) * deriv (ρ γ) r, (min r 1) ^ (2 : ℝ) * deriv (v γ) r))
        (fun r => ((min r 1) ^ (3 : ℝ) * deriv ρ₀ r, (min r 1) ^ (2 : ℝ) * deriv v₀ r))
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
  exact ⟨fun γ => (S γ).1, fun γ => (S γ).2, ρ₀, v₀, hS, hEnd,
    bondi_radial_derivatives_uniform_weighted_limit p _ _ ρ₀ v₀ hS hEnd 3 2 (by norm_num) (by norm_num)⟩

example : ∃ m : ℝ → ℝ,
    (∀ r > 0, IsBondiPolytropicProfileAt (3 / 2) r (m r)) ∧
      |1 * deriv m 1 / m 1| ≤ 5 ∧ deriv m 1 = -1 / 2 := by
  obtain ⟨m, hm, hDer⟩ := bondi_polytropic_transonic_profile (3 / 2) (by norm_num) (by norm_num)
  refine ⟨m, hm, bondi_polytropic_mach_logSlope_bound (3 / 2) le_rfl (by norm_num) m hm 1 one_pos, ?_⟩
  rw [hDer.deriv]
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  convert congrArg (fun a : ℝ => -a) hs using 1 <;> norm_num

end Coelestis.Astrophysics
