import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel

/-!
# GR-45 · Compact time-level checks

The real line with its identity time coordinate has the singleton zero level.
The product of this real coordinate with a compact spatial factor shows that
the compact level can also contain several distinct points; with the unit
interval as spatial factor the level is a compact continuum. The incompleteness
corollary is applied with a two-geodesic interface in which the complete geodesic
focuses and the maximizing one is therefore incomplete.
-/

set_option autoImplicit false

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

/-- Witness with a connected, non-singleton compact level `{0} × [0, 1]`. -/
example : CompactTimeBottleneck (fun (a b : ℝ × unitInterval) => a.1 < b.1)
    (({0} : Set ℝ) ×ˢ (univ : Set unitInterval)) := by
  have hLevel : (Prod.fst : ℝ × unitInterval → ℝ) ⁻¹' {0} = ({0} : Set ℝ) ×ˢ univ := by
    ext x
    simp
  rw [← hLevel]
  apply hawking_penrose_compact_time_bottleneck continuous_fst (fun t => (t, 0))
    (continuous_id.prodMk continuous_const) (fun _ => rfl) (fun _ _ h => h)
  rw [hLevel]
  exact isCompact_singleton.prod isCompact_univ

/-- Witness for the incompleteness corollary: `G = Bool`, where `true` is the
complete (hence focusing) geodesic and `false` the maximizing one. -/
example : ∃ g : Bool, g = false ∧ ¬ g = true :=
  hawking_penrose_incomplete_of_compact_time_level (chronological := (· < ·))
    (time := id) continuous_id id continuous_id (fun _ => rfl) (fun _ _ h => h)
    isCompact_singleton (fun g => g = true) (fun g => g = true) (fun g => g = false)
    (fun _ => ⟨false, rfl⟩) (fun _ h => h) (fun g hConj hMax => by simp_all)

/-- On the straight path from −1 to 1, the zero level occurs exactly at the midpoint. -/
example (s : unitInterval) :
    ((2 : ℝ) * s.val - 1 : ℝ) ∈ (id : ℝ → ℝ) ⁻¹' {0} ↔ s.val = 1 / 2 := by
  change (2 * s.val - 1 = 0) ↔ s.val = 1 / 2
  constructor <;> intro h <;> linarith

end Coelestis.GeneralRelativity
