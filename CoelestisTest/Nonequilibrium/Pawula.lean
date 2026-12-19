import Coelestis.Nonequilibrium.Pawula

/-! NE-21 · A probability-valued family with vanishing infinitesimal
moments, and a deterministic increment whose moment is computed exactly. -/

open Filter MeasureTheory Set
open scoped Topology

namespace CoelestisTest.Nonequilibrium

open Coelestis.Nonequilibrium

private noncomputable def stationaryIncrement (_ : ℝ) : Measure ℝ := Measure.dirac 0

local instance (t : ℝ) : IsProbabilityMeasure (stationaryIncrement t) := by
  unfold stationaryIncrement
  infer_instance

example :
    (∀ n : ℕ, n ≥ 3 → (0 : ℝ) = 0) ∨ (∀ N : ℕ, ∃ n ≥ N, (0 : ℝ) ≠ 0) := by
  apply pawula_truncation stationaryIncrement (fun _ => 0)
  · intro t _ n
    exact integrable_dirac (by simp)
  · intro n hn
    have hZero : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    have hZeroMoment : pawulaMoment stationaryIncrement n = fun _ => 0 := by
      funext t
      simp [pawulaMoment, stationaryIncrement, integral_dirac, hZero]
    rw [hZeroMoment]
    exact tendsto_const_nhds

example : pawulaMoment (fun _ => Measure.dirac 2) 3 2 = 4 := by
  norm_num [pawulaMoment, integral_dirac]

end CoelestisTest.Nonequilibrium
