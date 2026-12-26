import Coelestis.Electromagnetism.LorenzGaugeNullMode

/-!
Tests for `Coelestis.Electromagnetism.LorenzGaugeNullMode` (catalogue id EL-07).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- `k = (1, 1)` is null and nonzero, and `a = (1, 0)` is not transverse. -/
example : (∑ i : Fin 2, lorenzSign i * (![1, 1] : Fin 2 → ℝ) i ^ 2) = 0 := by
  norm_num [Fin.sum_univ_two, lorenzSign]

example : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) i) ≠ 0 := by
  norm_num [Fin.sum_univ_two]

end Coelestis.Electromagnetism.Test
