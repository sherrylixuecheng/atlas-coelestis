import Coelestis.Astrophysics.BondiPolytropicPositiveAxisUniqueness

/-! AC-16 · The selected polytropic conditions hold for γ = 4/3, and determine
the interior and exterior physical values. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) :
    ∃ ρ v : ℝ → ℝ, IsBondiPolytropicCriticalFlow p (4 / 3) ρ v ∧
      ∀ σ u : ℝ → ℝ, IsBondiPolytropicCriticalFlow p (4 / 3) σ u →
        σ (p.G * p.M / (8 * p.c ^ 2)) = ρ (p.G * p.M / (8 * p.c ^ 2)) ∧
        u (p.G * p.M / (2 * p.c ^ 2)) = v (p.G * p.M / (2 * p.c ^ 2)) := by
  have hγ₁ : (1 : ℝ) < 4 / 3 := by norm_num
  have hγ₂ : (4 / 3 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨ρ, v, _, _, hFields, hFlux, hBern, _, hInner, hSonic, hOuter⟩ :=
    bondi_polytropic_classical_global_solution p (4 / 3) hγ₁ hγ₂
  have hFlow : IsBondiPolytropicCriticalFlow p (4 / 3) ρ v :=
    ⟨fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩, hFlux, hBern, hInner, hSonic, hOuter⟩
  refine ⟨ρ, v, hFlow, fun σ u hOther => ?_⟩
  have h := bondi_polytropic_positive_axis_unique p (4 / 3) hγ₁ hγ₂ σ u ρ v hOther hFlow
  have hInnerPos : 0 < p.G * p.M / (8 * p.c ^ 2) :=
    div_pos (mul_pos p.hG p.hM) (mul_pos (show (0 : ℝ) < 8 by norm_num) (pow_pos p.hc 2))
  have hOuterPos : 0 < p.G * p.M / (2 * p.c ^ 2) :=
    div_pos (mul_pos p.hG p.hM) (mul_pos two_pos (pow_pos p.hc 2))
  exact ⟨h.1 (Set.mem_Ioi.mpr hInnerPos), h.2 (Set.mem_Ioi.mpr hOuterPos)⟩

example : ∃ ρ v : ℝ → ℝ,
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    IsBondiPolytropicCriticalFlow p (4 / 3) ρ v ∧ ρ (1 / 4) = 8 := by
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  have hγ₁ : (1 : ℝ) < 4 / 3 := by norm_num
  have hγ₂ : (4 / 3 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨ρ, v, _, _, hFields, hFlux, hBern, _, hInner, hSonic, hOuter⟩ :=
    bondi_polytropic_classical_global_solution p (4 / 3) hγ₁ hγ₂
  have hFlow : IsBondiPolytropicCriticalFlow p (4 / 3) ρ v :=
    ⟨fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩, hFlux, hBern, hInner, hSonic, hOuter⟩
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hCrossing : v (1 / 4) ^ 2 = bondiSoundSq (4 / 3) p.c p.ρinf (ρ (1 / 4)) := by
    norm_num [p] at hSonic
    exact hSonic
  have hAt := hFields _ hr
  have hDensity := (bondi_polytropic_sonic hγ₁ hγ₂ p.hc p.hρinf hFlux hBern hr hAt.1 hAt.2.1
    hAt.2.2.1.hasDerivAt hAt.2.2.2.hasDerivAt hCrossing).2.1
  refine ⟨ρ, v, hFlow, ?_⟩
  norm_num [p, Real.rpow_natCast] at hDensity ⊢
  exact hDensity

end Coelestis.Astrophysics
