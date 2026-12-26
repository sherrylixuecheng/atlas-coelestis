import Coelestis.QuantumFieldTheory.GravMomentRegion

/-! Tests for QF-50. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open GravBootstrap

/-- An interior point of the region is realized. -/
example : ∃ S : Spectrum 10, S.g0 = 1 ∧ S.g2 = 1 / 4 ∧ S.g4 = 1 / 10 :=
  (grav_moment_region_iff 1 (1 / 4) (1 / 10)).2 (Or.inr (by norm_num))

/-- The excluded face: `(1, 1/4, 1/8)` obeys both vendored inequalities and is not realized. -/
example : (1 / 4 : ℝ) ^ 2 ≤ 1 * (1 / 8) ∧ (1 / 8 : ℝ) ≤ 1 / 2 * (1 / 4) ∧
    ¬ ∃ S : Spectrum 10, S.g0 = 1 ∧ S.g2 = 1 / 4 ∧ S.g4 = 1 / 8 := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  rcases (grav_moment_region_iff 1 (1 / 4) (1 / 8)).1 h with h | h
  · norm_num at h
  · have := h.2.2.2.2 (by norm_num)
    norm_num at this

end Coelestis.QuantumFieldTheory
