import Coelestis.Elasticity.DislocationPileUpExtentLimit

/-!
# EA-13 · One-mobile extent

With unit applied stress and unit interaction, the one-mobile equilibrium
has dimensional extent 1 and normalized last-site coordinate 2.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : ∃ x : Fin 2 → ℝ, x 0 = 0 ∧ StrictMono x ∧ discretePileUpDrive x 1 1 1 = 0 ∧
    discretePileUpExtent x = 1 ∧ pileUpNormalizedPosition x 1 1 0 = 2 := by
  obtain ⟨x, ⟨hp, hmono, hbalance⟩, _⟩ :=
    discretePileUp_equilibrium_existsUnique 1 0 1 1 one_pos one_pos
  have h := hbalance 1 (by decide)
  have hx : 0 < x 1 := by
    simpa only [hp] using hmono (show (0 : Fin 2) < 1 by decide)
  have he : x 1 = 1 := by
    have h' : 1 - 1 / x 1 = 0 := by
      simpa [discretePileUpDrive, Fin.sum_univ_two, hp] using h
    field_simp [hx.ne'] at h'
    linarith
  refine ⟨x, hp, hmono, h, ?_, ?_⟩
  · change x 1 - x 0 = 1
    norm_num [he, hp]
  · change ((2 * 1 / 1) * (x 1 - x 0)) / (0 + 1) = 2
    norm_num [he, hp]

end Coelestis.Elasticity
