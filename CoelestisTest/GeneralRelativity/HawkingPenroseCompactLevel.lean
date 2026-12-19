import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel

/-!
# GR-45 · Compact time-level checks

The real line with its identity time coordinate has the singleton zero level.
The product of this real coordinate with a compact spatial factor shows that
the compact level can also contain several distinct points.
-/

namespace Coelestis.GeneralRelativity

open Set

example : CompactTimeBottleneck (· < ·) ({0} : Set ℝ) :=
  hawking_penrose_compact_time_bottleneck (time := id) continuous_id id
    continuous_id (fun _ => rfl) (fun _ _ h => h) isCompact_singleton

example : CompactTimeBottleneck (fun (a b : Bool × ℝ) => a.2 < b.2)
    ((univ : Set Bool) ×ˢ ({0} : Set ℝ)) := by
  have hLevel : (Prod.snd : Bool × ℝ → ℝ) ⁻¹' {0} = (univ : Set Bool) ×ˢ {0} := by
    ext x
    simp
  rw [← hLevel]
  apply hawking_penrose_compact_time_bottleneck continuous_snd (fun t => (true, t))
    (continuous_const.prodMk continuous_id) (fun _ => rfl) (fun _ _ h => h)
  rw [hLevel]
  exact isCompact_univ.prod isCompact_singleton

/-- On the straight path from −1 to 1, the zero level occurs exactly at the midpoint. -/
example (s : unitInterval) :
    ((2 : ℝ) * s.val - 1 : ℝ) ∈ (id : ℝ → ℝ) ⁻¹' {0} ↔ s.val = 1 / 2 := by
  change (2 * s.val - 1 = 0) ↔ s.val = 1 / 2
  constructor <;> intro h <;> linarith

end Coelestis.GeneralRelativity
