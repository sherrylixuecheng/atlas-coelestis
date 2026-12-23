import CoelestisStatements.CriticalPhenomena.XYChargeTransport
import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Exponential decay of free planar XY correlations at high temperature

Use the larger coordinate displacement as the integer test height.
A site meets at most two horizontal and two vertical bonds. The charge
recursion therefore gives (4β)^r uniformly in the free box and in its
limit. This is a sufficient high-temperature regime, not a formula for
the transition or a proof of the low-temperature power law.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena.XYFourier

def axis (b : Bool) : ℤ × ℤ := if b then (1,0) else (0,1)

def edges (n : ℕ) : Finset ((ℤ × ℤ) × Bool) :=
  ((planarXYBox n).product Finset.univ).filter fun e => e.1 + axis e.2 ∈ planarXYBox n

def charge (n : ℕ) (x y : ℤ × ℤ) (i : ↥(planarXYBox n)) : ℤ :=
  (if x = i.val then 1 else 0) - (if y = i.val then 1 else 0)

def bondCharge (n : ℕ) (e : (ℤ × ℤ) × Bool) := charge n e.1 (e.1 + axis e.2)

theorem charge_phase {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (θ : ↥(planarXYBox n) → ℝ) :
    Real.cos (phase (charge n x y) θ) = planarXYDot n θ x y := by
  sorry

theorem charge_pairing {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (t : ℤ × ℤ → ℤ) :
    pairing (fun i : ↥(planarXYBox n) => t i.val) (charge n x y) = t x - t y := by
  sorry

theorem box_weight (n : ℕ) (β : ℝ) :
    weight (edges n) (bondCharge n) β = planarXYWeight n β := by
  sorry

theorem box_degree (n : ℕ) (i : ↥(planarXYBox n)) :
    (∑ e ∈ edges n, |(bondCharge n e i : ℝ)|) ≤ 4 := by
  sorry

theorem box_direction {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) (β : ℝ) (hb : 0 ≤ β) (t : ℤ × ℤ → ℤ)
    (ht : ∀ z b, |t z - t (z + axis b)| ≤ 1) :
    |planarXYCorrelation n β x y| ≤ (4 * β) ^ (t x - t y).natAbs := by
  sorry

theorem box_decay {n : ℕ} {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n)
    (hy : y ∈ planarXYBox n) {β : ℝ} (hb : 0 ≤ β) :
    |planarXYCorrelation n β x y| ≤ (4 * β) ^ planarXYRadius x y := by
  sorry

theorem free_high_temperature_decay {β : ℝ} (hb : 0 ≤ β) (x y : ℤ × ℤ) :
    |FreeXY.freeCorrelation β x y| ≤ (4 * β) ^ planarXYRadius x y := by
  sorry

end Coelestis.CriticalPhenomena.XYFourier
