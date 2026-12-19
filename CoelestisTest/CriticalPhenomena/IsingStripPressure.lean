import Coelestis.CriticalPhenomena.IsingStripPressure

/-! CP-05 · At zero coupling and width one the spin sum doubles at every step. -/

open Matrix Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (h : ℕ) : isingTorusPartition 0 h 0 = (2 : ℝ) ^ (h + 1) := by
  simp [isingTorusPartition, Fintype.card_fun]

example : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 0 h 0) / ((h : ℝ) + 1))
    atTop (𝓝 (Real.log 2)) := by
  have he : isingTorusTransfer 0 0 *ᵥ (fun _ => (1 : ℝ)) = (2 : ℝ) • (fun _ => (1 : ℝ)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, isingTorusTransfer, Fintype.card_fun]
  simpa using isingStrip_pressure 0 0 2 (fun _ => 1) (by norm_num) (fun _ => one_pos) he

end Coelestis.CriticalPhenomena
