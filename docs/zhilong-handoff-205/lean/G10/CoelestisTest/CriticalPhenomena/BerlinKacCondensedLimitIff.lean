import Coelestis.CriticalPhenomena.BerlinKacCondensedLimitIff

/-!
# Tests for the condensed limit criterion (CP-57)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Filter
open scoped Topology

/-- Non-vacuity below criticality: finite saddles exist, so the uncondensed limit applies. -/
example {β : ℝ} (hβ : 0 < β) (hβc : β < (berlinKacCriticalBeta 3).toReal) :
    ∃ m : ℕ → ℝ, Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap 3 L) β (m L) /
      (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy 3 β)) := by
  choose m hm _ using fun L => berlinKac_torus_saddle_existsUnique 3 L β hβ
  exact ⟨m, berlinKac_torus_uncondensed_limit 3 le_rfl hβ hβc m (fun L => (hm L).1)
    fun L => (hm L).2⟩

/-- At the critical value itself the condensed formula holds. -/
example : ∃ m : ℕ → ℝ, Tendsto (fun L =>
    berlinKacSaddleAction (berlinKacTorusGap 3 L) (berlinKacCriticalBeta 3).toReal (m L) /
      (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (-(∫ x in bkCube 3, Real.log (bkCubeGap x)))) := by
  obtain ⟨m, _, h⟩ := (berlinKac_condensed_limit_iff 3 le_rfl
    (berlinKacCriticalBeta_toReal_pos 3 le_rfl)).mpr (berlinKac_cube_integral_inv_gap 3 le_rfl).le
  exact ⟨m, h⟩

end Coelestis.CriticalPhenomena.Test
