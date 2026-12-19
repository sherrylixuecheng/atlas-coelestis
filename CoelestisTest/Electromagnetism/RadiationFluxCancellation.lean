import Coelestis.Electromagnetism.RadiationFluxCancellation

open Matrix MeasureTheory Filter
open scoped Topology

namespace Coelestis.Electromagnetism.Test

-- Nonzero outgoing fields with equal impedance and exactly zero residual.
example :
    ![0, 0, (1 : ℂ)] ⬝ᵥ
      (![1, 0, 0] ⨯₃ ![-1, 0, 0] - ![0, 1, 0] ⨯₃ ![0, 1, 0]) = 0 := by
  norm_num [cross_apply, dotProduct, Fin.sum_univ_three]

example : (0 : ℂ) = 0 := by
  apply reciprocity_source_eq_zero_of_radiation_bounds
    (μ := Measure.dirac ()) (B₁ := fun _ _ _ => 1) (B₂ := fun _ _ _ => 1)
    (R₁ := fun _ _ _ => 0) (R₂ := fun _ _ _ => 0) (C := 1) (ε := fun _ => 0)
    (source := 0)
  · exact tendsto_const_nhds
  · exact Eventually.of_forall (fun _ _ _ => by simp)
  · exact Eventually.of_forall (fun _ => by simp)

end Coelestis.Electromagnetism.Test
