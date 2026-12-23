import CoelestisStatements.CriticalPhenomena.PlanarXYBondComparison
import CoelestisStatements.CriticalPhenomena.PlanarXYLimit
import CoelestisStatements.CriticalPhenomena.PlanarXYZeroCoupling

/-!
# CP-22 · Free square-box XY limit

Push the uniform one-turn reference law to Haar measure. Projecting a
larger torus onto an inner square preserves that probability, so its
uncoupled exterior cancels exactly. The two free-box energies on the
common torus differ only by nonnegative bond increments. Comparison
therefore gives eventual monotonicity and full convergence for each pair.
No assertion about the critical inverse temperature is used or proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace Coelestis.CriticalPhenomena
namespace FreeXY

private abbrev Site := ℤ × ℤ
private abbrev Tor (n : ℕ) := ↥(planarXYBox n) → UnitAddCircle
private abbrev law (n : ℕ) : Measure (Tor n) := Measure.pi (fun _ => volume)

local instance oneTurn : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private def turn (n : ℕ) (x : Site) (t : Tor n) : UnitAddCircle :=
  if h : x ∈ planarXYBox n then t ⟨x,h⟩ else 0

private def phase (n : ℕ) (x y : Site) : Tor n →+ UnitAddCircle where
  toFun t := turn n x t - turn n y t
  map_zero' := by simp [turn]
  map_add' := by
    intro u v
    unfold turn
    split_ifs <;> simp [Pi.add_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

private def C (x : UnitAddCircle) := (AddCircle.toCircle x : ℂ).re
private def S (x : UnitAddCircle) := (AddCircle.toCircle x : ℂ).im

private def dot (n : ℕ) (x y : Site) (t : Tor n) := C (phase n x y t)

private def step (b : Bool) : Site := if b then (1,0) else (0,1)

private def bond (N n : ℕ) (x : Site) (b : Bool) (t : Tor N) : ℝ :=
  if x + step b ∈ planarXYBox n then dot N x (x + step b) t else 0

private def W (N n : ℕ) (β : ℝ) (t : Tor N) : ℝ :=
  Real.exp (β * ∑ x ∈ planarXYBox n, (bond N n x true t + bond N n x false t))

private def liftTurns (n : ℕ) (u : ↥(planarXYBox n) → ℝ) : Tor n :=
  fun i => ↑(u i)

private def restrictTor {n N : ℕ} (h : planarXYBox n ⊆ planarXYBox N) : Tor N →+ Tor n where
  toFun t i := t ⟨i.val,h i.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev Edge (N : ℕ) := ↥(planarXYBox N) × Bool
private def coef (N n : ℕ) (β : ℝ) (i : Edge N) : ℝ :=
  if i.1.val ∈ planarXYBox n ∧ i.1.val + step i.2 ∈ planarXYBox n then β else 0

private def arg (N : ℕ) (i : Edge N) := phase N i.1.val (i.1.val + step i.2)

/-- Increasing the free square preserves or increases every correlation of
two sites already inside the smaller box at nonnegative inverse temperature. -/
theorem planarXY_box_beta_mono {n N : ℕ} (hn : n ≤ N) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N γ x y := by
  sorry

/-- Box growth at fixed coupling. -/
theorem planarXY_box_mono {n N : ℕ} (hn : n ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) :
    planarXYCorrelation n β x y ≤ planarXYCorrelation N β x y := by
  sorry

/-- The entire free-box sequence converges at each nonnegative β. -/
theorem planarXY_free_limit {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 r) := by
  sorry

/-- The canonical infinite-volume value for nonnegative inverse temperatures. -/
noncomputable def freeCorrelation (β : ℝ) (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop (fun n => planarXYCorrelation n β x y)

theorem freeCorrelation_tendsto {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (freeCorrelation β x y)) := by
  sorry

/-- Passing the two monotonicity and positivity bounds to infinite volume. -/
theorem freeCorrelation_bounds {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β ≤ γ) (x y : ℤ × ℤ) :
    0 ≤ freeCorrelation β x y ∧ freeCorrelation β x y ≤ freeCorrelation γ x y ∧
      freeCorrelation γ x y ≤ 1 := by
  sorry

end FreeXY
end Coelestis.CriticalPhenomena
