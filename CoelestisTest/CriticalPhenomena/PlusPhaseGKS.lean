import Coelestis.CriticalPhenomena.PlusPhaseGKS

/-!
# Tests for the infinite-volume plus-phase GKS inequality (extends CP-12)

* Non-vacuity: the hypotheses hold together for the two-dimensional square lattice
  (GibbsMeasure's `latticeGraph 2`) with `J = 1`, `h = 1/2`, `β = 1` and `0 ≤ 1 ≤ 2`.
* Known answer: at `J = 1`, `h = 0` on `ℤ²` the plus-phase magnetisation at the origin is
  Georgii's spontaneous magnetisation `m*(β)` (definitional), and the magnetisation never
  exceeds `1` because the plus phase is a probability measure.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena.PlusPhaseGKSTest

/-- Non-vacuity witness for `plus_phase_gks_first` with a strictly positive field. -/
example : 0 ≤ plusMag (latticeGraph 2) 1 (1 / 2) 1 (0 : Fin 2 → ℤ) :=
  plus_phase_gks_first (latticeGraph 2) 1 (1 / 2) zero_le_one (by norm_num) zero_le_one _

/-- Non-vacuity witness for `plus_phase_magnetization_mono_beta`. -/
example : plusMag (latticeGraph 2) 1 (1 / 2) 1 (0 : Fin 2 → ℤ)
    ≤ plusMag (latticeGraph 2) 1 (1 / 2) 2 (0 : Fin 2 → ℤ) :=
  plus_phase_magnetization_mono_beta (latticeGraph 2) 1 (1 / 2) zero_le_one (by norm_num)
    zero_le_one one_le_two _

/-- Known answer: at zero field on `ℤ²` the plus-phase magnetisation at the origin is the
spontaneous magnetisation `m*(β)`. -/
example (β : ℝ) : plusMag (latticeGraph 2) 1 0 β (0 : Fin 2 → ℤ) = spontaneousMagnetisation β :=
  rfl

/-- Known answer: the plus-phase magnetisation is at most `1`. -/
example (β : ℝ) (i : Fin 2 → ℤ) : plusMag (latticeGraph 2) 1 0 β i ≤ 1 := by
  have hle : ((plusState (latticeGraph 2) 1 0 β : Measure ((Fin 2 → ℤ) → Bool))
      {σ | σ i = true}).toReal ≤ 1 := by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact prob_le_one
  rw [plusMag]
  linarith

end Coelestis.CriticalPhenomena.PlusPhaseGKSTest
