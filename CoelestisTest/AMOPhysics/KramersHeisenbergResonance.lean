import Coelestis.AMOPhysics.KramersHeisenbergResonance

/-! AM-22 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
namespace Coelestis.AMOPhysics.Test

-- Known answer: away from resonance the weight is an empty sum.
example : khResonantWeight (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 0 0 (1 / 2) (1 / 2) =
    0 := by
  norm_num [khResonantWeight, Fin.sum_univ_two]

-- Known answer: on resonance the coefficient of t² is −1/2.
example : Tendsto (fun t : ℝ =>
    QuantumDynamics.dysonOrderedTerm
      (khInteraction (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 1 1) 2 t
      ((0 : Fin 2), false, true) ((0 : Fin 2), true, false) / (t : ℂ) ^ 2) atTop
    (𝓝 (-(1 / 2))) := by
  have h := tendsto_secondOrderAmplitude_div_sq (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0]
    !![0, 1; 1, 0] 0 0 1 1 (by ring)
  have hWeight : khResonantWeight (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 0 0 1 1 =
      1 := by
    norm_num [khResonantWeight, Fin.sum_univ_two]
  rwa [hWeight, mul_one] at h

end Coelestis.AMOPhysics.Test
