import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# GR-14 · Affine subpaths of a causal path

The affine unit-interval map includes both forward and reverse readings.
It is shared with the statement tree so that the parameter map used in
both marked-limit contracts is the same continuous map. Written by
GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set ContinuousMap

namespace Coelestis.GeneralRelativity

/-- The affine map of the unit interval from its parameter zero to a chosen start and
    from its parameter one to a chosen end. It also allows the reverse traversal. -/
noncomputable def hawkingPenrosePathPortion (a b : unitInterval) : C(unitInterval, unitInterval) := by
  let f (u : unitInterval) : ℝ := ((b : ℝ) - a) * u + a
  have hMem (u : unitInterval) : f u ∈ Icc (0 : ℝ) 1 := by
    have he : f u = (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) := by dsimp [f]; ring
    rw [he]
    have hu : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.2.2
    refine ⟨add_nonneg (mul_nonneg hu a.2.1) (mul_nonneg u.2.1 b.2.1), ?_⟩
    calc
      _ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left a.2.2 hu) (mul_le_mul_of_nonneg_left b.2.2 u.2.1)
      _ = 1 := by ring
  exact ⟨fun u ↦ ⟨f u, hMem u⟩,
    ((continuous_const.mul continuous_subtype_val).add continuous_const).subtype_mk hMem⟩

end Coelestis.GeneralRelativity
