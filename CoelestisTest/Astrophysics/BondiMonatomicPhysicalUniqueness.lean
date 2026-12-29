import Coelestis.Astrophysics.BondiMonatomicPhysicalUniqueness
import Coelestis.Astrophysics.BondiMonatomicClassicalGlobal

/-! AC-16 · The reconstructed fields witness the critical class. Changing
their density value at zero preserves the class and the positive-radius
comparison. -/

set_option autoImplicit false
open Filter Set

namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) :
    ∃ ρ σ v : ℝ → ℝ, IsBondiMonatomicCriticalFlow p ρ v ∧
      IsBondiMonatomicCriticalFlow p σ v ∧ ρ 1 = σ 1 ∧ ρ 0 ≠ σ 0 := by
  obtain ⟨ρ, v, hRho, hV, hFields, hFlux, hBern, _, _, _⟩ :=
    bondi_monatomic_classical_global_solution p
  let σ := Function.update ρ 0 (ρ 0 + 1)
  have hPosEq (r : ℝ) (hr : 0 < r) : ρ r = σ r :=
    (Function.update_of_ne hr.ne' _ _).symm
  have hRho' : Tendsto σ atTop (nhds p.ρinf) :=
    hRho.congr' ((eventually_gt_atTop (0 : ℝ)).mono hPosEq)
  have hFlow : IsBondiMonatomicCriticalFlow p ρ v := ⟨hRho, hV, hFields, hFlux, hBern⟩
  have hOther : IsBondiMonatomicCriticalFlow p σ v := by
    refine ⟨hRho', hV, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨hDensity, hSpeed, hDensityDiff, hSpeedDiff⟩ := hFields r hr
      have hNear : σ =ᶠ[nhds r] ρ := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact (hPosEq s hs).symm
      have hDiff : DifferentiableAt ℝ σ r :=
        hDensityDiff.congr_of_eventuallyEq hNear
      exact ⟨hPosEq r hr ▸ hDensity, hSpeed, hDiff, hSpeedDiff⟩
    · intro r hr
      rw [← hPosEq r hr]
      exact hFlux r hr
    · intro r hr
      rw [← hPosEq r hr]
      exact hBern r hr
  have hEqual := bondi_monatomic_critical_positive_axis_unique p ρ v σ v hFlow hOther
  refine ⟨ρ, σ, v, hFlow, hOther, hEqual.1 (mem_Ioi.mpr one_pos), ?_⟩
  simp [σ]

end Coelestis.Astrophysics
