import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-! AC-16 · A γ=4/3 polytropic branch crosses a positive physical sonic point. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example : ∃ ρ v : ℝ → ℝ,
    0 < ρ (1 / 4) ∧ 0 < v (1 / 4) ∧ v (1 / 4) ^ 2 = bondiSoundSq (4 / 3) 1 1 (ρ (1 / 4)) := by
  let p : BondiPhysicalParameters :=
    ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  obtain ⟨ρ, v, _, _, hFields, _, _, _, _, hSonic, _⟩ :=
    bondi_polytropic_classical_global_solution p (4 / 3) (by norm_num) (by norm_num)
  have hr := hFields (1 / 4) (by norm_num)
  refine ⟨ρ, v, hr.1, hr.2.1, ?_⟩
  norm_num [p] at hSonic
  norm_num [bondiSoundSq] at hSonic ⊢
  exact hSonic

end Coelestis.Astrophysics
