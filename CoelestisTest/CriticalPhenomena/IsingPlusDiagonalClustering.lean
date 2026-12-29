import Coelestis.CriticalPhenomena.IsingPlusDiagonalClustering

/-! A zero-coupling witness for the clustering hypothesis and a deterministic
all-plus check of the two-spin observable. -/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal Topology

namespace Coelestis.CriticalPhenomena

example :
    (plusState (latticeGraph 2) 0 0 1 : Measure ((Fin 2 → ℤ) → Bool)) ∈
      (G (isingSpecification (latticeGraph 2) 0 0 1)).extremePoints ℝ≥0∞ :=
  ising_plusState_mem_extremePoints (latticeGraph 2) 0 0 1 le_rfl zero_le_one

example (n : ℕ) :
    (∫ σ : (Fin 2 → ℤ) → Bool, spin (σ 0) * spin (σ (fun _ : Fin 2 => (n : ℤ)))
      ∂Measure.dirac (fun _ => true)) = 1 := by
  rw [integral_dirac]
  norm_num [spin]

end Coelestis.CriticalPhenomena
