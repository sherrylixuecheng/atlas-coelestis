import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# MK-20 · Stereology on grids and stationary random media

For a rectangular product grid with uniform equal-volume cells, use coordinate
sections with uniform intercept. The occupied volume fraction equals the mean
occupied area fraction over parallel slices, the mean occupied length fraction
over parallel lines, and the mean point indicator. The proof regroups finite
sums using the product grid. For a stationary random medium, Fubini also gives the common
expected fraction for any normalized probe measure independent of the specimen.
No ergodic convergence for a single specimen is claimed.
-/

open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Uniform point, line and plane sampling give the same expected occupancy on a voxel grid. -/
theorem voxel_stereology {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (occupied : X × (Y × Z) → Bool) :
    let point : X × (Y × Z) → ℝ := fun p => if occupied p then 1 else 0
    let line : X → Y → ℝ := fun x y => (∑ z, point (x, y, z)) / Fintype.card Z
    let plane : X → ℝ := fun x =>
      (∑ yz : Y × Z, point (x, yz)) / (Fintype.card Y * Fintype.card Z)
    let volume := (∑ p, point p) / (Fintype.card X * Fintype.card Y * Fintype.card Z)
    (∑ x, plane x) / Fintype.card X = volume ∧
      (∑ x, ∑ y, line x y) / (Fintype.card X * Fintype.card Y) = volume := by
  dsimp
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  constructor <;> (congr 1; ext x; congr 1; ext y; congr 1; ext z; rw [div_div]; ring)

open MeasureTheory in
/-- Delesse's expectation identity for any normalized sampling measure independent
of the specimen. Uniform random points, lines, areas and volumes are special cases.
First-order stationarity is assumed. -/
theorem stationary_stereology {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (occupied : Ω → X → ℝ) (p : ℝ)
    (hm : Measurable (Function.uncurry occupied))
    (hi : ∀ ω x, occupied ω x = 0 ∨ occupied ω x = 1)
    (hs : ∀ x, ∫ ω, occupied ω x ∂μ = p) :
    (∫ ω, ∫ x, occupied ω x ∂ν ∂μ) = p := by
  have h : Integrable (Function.uncurry occupied) (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    rcases z with ⟨ω,x⟩
    change ‖occupied ω x‖ ≤ (1 : ℝ)
    rcases hi ω x with h | h <;> simp [h]
  rw [integral_integral_swap h]
  simp [hs]

end Coelestis.Microstructure
