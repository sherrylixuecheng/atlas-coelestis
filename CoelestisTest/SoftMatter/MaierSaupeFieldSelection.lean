import Coelestis.SoftMatter.MaierSaupeFieldSelection

/-! PS-91 · Exact isotropic slope and selection on the strong-coupling side of the spinodal. -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter Filter Set
open scoped Topology

/-- At inverse coupling 1/20, the zero-field fixed point has slope two. -/
example : maierSaupeFieldUpdate (1 / 20) 0 = 0 ∧
    HasDerivAt (maierSaupeFieldUpdate (1 / 20)) 2 0 := by
  have h := maierSaupe_field_update_isotropic_response (1 / 20) (by norm_num)
  norm_num at h
  exact h

/-- At inverse coupling 1/20 a concrete choice inside the seed interval, its midpoint,
converges to the least positive fixed point. -/
example : ∃ ε > 0, ∃ y : ℝ,
    IsLeast {z : ℝ | 0 < z ∧ maierSaupeFieldUpdate (1 / 20) z = z} y ∧
      Tendsto (fun n : ℕ => (maierSaupeFieldUpdate (1 / 20))^[n] (ε / 2)) atTop (𝓝 y) := by
  obtain ⟨ε, hε, y, hy, hSeeds⟩ :=
    maierSaupe_small_positive_seed_selects_least (1 / 20) (by norm_num) (by norm_num)
  exact ⟨ε, hε, y, hy, hSeeds (ε / 2) ⟨by positivity, by linarith⟩⟩

end CoelestisTest.SoftMatter
