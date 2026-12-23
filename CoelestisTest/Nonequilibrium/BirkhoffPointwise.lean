import Coelestis.Nonequilibrium.BirkhoffPointwise

/-! NE-17 · Identity dynamics with a constant signal, a two-step orbit check, and a
non-degenerate witness: the swap on `Bool` preserves `δ_true + δ_false` and the
indicator of `true` is a non-constant integrable observable. Its two-step time average
from `true` is `1/2`. -/

open MeasureTheory MeasurableSpace Filter Coelestis.Nonequilibrium
open scoped Topology
set_option autoImplicit false

example (a : ℝ) :
    ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), Tendsto
      (fun n => birkhoffAverage ℝ id (fun _ : ℝ => a) n x) atTop (𝓝 a) := by
  simpa only [condExp_const (invariants_le id)] using
    birkhoff_pointwise_condExp (MeasurePreserving.id (Measure.dirac (0 : ℝ)))
      (integrable_const a)

example : birkhoffAverage ℝ (fun x : ℝ => -x) id 2 3 = 0 := by
  norm_num [birkhoffAverage, birkhoffSum, Finset.sum_range_succ]

/-- Known answer: the swap orbit of `true` averages the indicator of `true` to `1/2`. -/
example : birkhoffAverage ℝ Bool.not (fun b : Bool => if b then (1 : ℝ) else 0) 2 true = 1 / 2 := by
  simp only [birkhoffAverage, birkhoffSum, Finset.sum_range_succ, Finset.sum_range_zero,
    Function.iterate_zero, Function.iterate_one, id_eq, Bool.not_true]
  norm_num

/-- Witness: a non-identity measure-preserving map with a non-constant observable. -/
example :
    ∀ᵐ x ∂(Measure.dirac true + Measure.dirac false), Tendsto
      (fun n => birkhoffAverage ℝ Bool.not (fun b : Bool => if b then (1 : ℝ) else 0) n x) atTop
      (𝓝 (((Measure.dirac true + Measure.dirac false))[fun b : Bool => if b then (1 : ℝ) else 0 |
        invariants Bool.not] x)) :=
  birkhoff_pointwise_condExp
    ⟨measurable_of_finite _, by
      rw [Measure.map_add _ _ (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _),
        Measure.map_dirac' (measurable_of_finite _)]
      simp only [Bool.not_true, Bool.not_false]
      exact add_comm _ _⟩
    Integrable.of_finite
