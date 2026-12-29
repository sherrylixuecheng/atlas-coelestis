import Coelestis.Elasticity.DislocationPileUpHallPetchLimit

/-!
# EA-13 · One-mobile threshold

For unit pair coefficient and unit critical leading stress, one mobile
dislocation and its pinned leader use drive 1/2. The actual equilibrium has
extent 2, and the force at the pin is exactly the critical stress 1.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : ∃ x : Fin 2 → ℝ,
    x 0 = 0 ∧ StrictMono x ∧ discretePileUpDrive x 1 (discretePileUpThresholdDrive 1 0) 1 = 0 ∧
      discretePileUpExtent x = 2 ∧ discretePileUpDrive x 1 (discretePileUpThresholdDrive 1 0) 0 = 1 := by
  have ht : discretePileUpThresholdDrive 1 0 = (1 : ℝ) / 2 := by norm_num [discretePileUpThresholdDrive]
  obtain ⟨x, ⟨hpin, hx, hbal⟩, _⟩ :=
    discretePileUp_equilibrium_existsUnique 1 0 1 (1 / 2) one_pos (by norm_num)
  have hmobile := hbal 1 (by decide)
  have hpos : 0 < x 1 := by simpa only [hpin] using hx (show (0 : Fin 2) < 1 by decide)
  have he : x 1 = 2 := by
    have h : 1 / 2 - 1 / x 1 = 0 := by
      simpa [discretePileUpDrive, Fin.sum_univ_two, hpin] using hmobile
    field_simp [hpos.ne'] at h
    linarith
  refine ⟨x, hpin, hx, by simpa only [ht] using hmobile, ?_, ?_⟩
  · change x 1 - x 0 = 2
    norm_num [he, hpin]
  · rw [ht, discretePileUp_leaderStress x 1 (1 / 2) hx one_pos hbal]
    norm_num

end Coelestis.Elasticity
