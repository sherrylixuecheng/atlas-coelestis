import Coelestis.Astrophysics.BondiPolytropicCriticalSelection

/-! AC-16 · The global solution meets the branch selection hypotheses.
For γ = 4/3 and unit physical parameters the selected rate is (2πsqrt{2}). -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example :
    ∃ ρ v : ℝ → ℝ,
      let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
      IsBondiPolytropicCriticalFlow p (4 / 3) ρ v ∧
        4 * Real.pi * (1 / 8) ^ 2 * ρ (1 / 8) * v (1 / 8) = 2 * Real.pi * Real.sqrt 2 := by
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  have hγ₁ : (1 : ℝ) < 4 / 3 := by norm_num
  have hγ₂ : (4 / 3 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨ρ, v, hDensityInf, hSpeedInf, hFields, hFlux, hBern, _, hInner, _, _⟩ :=
    bondi_polytropic_classical_global_solution p (4 / 3) hγ₁ hγ₂
  have hSupersonic : ∃ r > 0, bondiSoundSq (4 / 3) p.c p.ρinf (ρ r) < v r ^ 2 := by
    refine ⟨1 / 8, by norm_num, hInner _ (by norm_num) ?_⟩
    norm_num [p]
  have hSamplePos : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨hRate, hCritical⟩ := bondi_polytropic_critical_of_supersonic p (4 / 3) hγ₁ hγ₂
    (4 * Real.pi * (1 / 8) ^ 2 * ρ (1 / 8) * v (1 / 8)) ρ v hFields
    (fun r hr => (hFlux r hr).trans (hFlux _ hSamplePos).symm) hBern
    hDensityInf hSpeedInf hSupersonic
  refine ⟨ρ, v, hCritical, hRate.trans ?_⟩
  norm_num [p, Real.rpow_natCast]
  ring

end Coelestis.Astrophysics
