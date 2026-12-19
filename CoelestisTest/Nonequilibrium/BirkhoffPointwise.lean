import Coelestis.Nonequilibrium.BirkhoffPointwise

/-! NE-17 · Identity dynamics with a constant signal and a two-step orbit check. -/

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
