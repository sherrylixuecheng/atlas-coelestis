import Coelestis.Nonequilibrium.BoltzmannCollisionEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Coelestis.Nonequilibrium.Test

open MeasureTheory

/-- With a single collision of weight one and products two and one, dissipation is log(2)/4. -/
example :
    collisionEntropyDissipation (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 2)
      (fun _ => 1) = Real.log 2 / 4 := by
  norm_num [collisionEntropyDissipation, collisionEntropyPair, integral_const]

/-- Positive unequal products satisfy the hypotheses and give strict local dissipation. -/
example : 0 < collisionEntropyPair 2 1 := by
  apply lt_of_le_of_ne (collisionEntropyPair_nonneg (by norm_num) (by norm_num))
  intro h
  have := (collisionEntropyPair_eq_zero_iff (by norm_num) (by norm_num)).mp h.symm
  norm_num at this

end Coelestis.Nonequilibrium.Test
