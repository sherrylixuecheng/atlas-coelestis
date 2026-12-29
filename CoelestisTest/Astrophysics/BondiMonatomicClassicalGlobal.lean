import Coelestis.Astrophysics.BondiMonatomicClassicalGlobal

/-! AC-16 · For unit physical parameters the reconstructed fields are
classical and subsonic at r = 1, with mass flux π. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

example :
    ∃ ρ v : ℝ → ℝ,
      Tendsto ρ atTop (𝓝 1) ∧ Tendsto v atTop (𝓝 0) ∧
      DifferentiableAt ℝ ρ 1 ∧ DifferentiableAt ℝ v 1 ∧
      v 1 ^ 2 < (ρ 1) ^ (2 / 3 : ℝ) ∧ 4 * Real.pi * ρ 1 * v 1 = Real.pi := by
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  obtain ⟨ρ, v, hRho, hV, hFields, hFlux, _, _, hSubsonic, _⟩ :=
    bondi_monatomic_classical_global_solution p
  refine ⟨ρ, v, hRho, hV, (hFields 1 one_pos).2.2.1, (hFields 1 one_pos).2.2.2, ?_, ?_⟩
  · norm_num [p, bondiSoundSq] at hSubsonic
    exact hSubsonic 1 one_pos
  · simpa [p] using hFlux 1 one_pos

end Coelestis.Astrophysics
