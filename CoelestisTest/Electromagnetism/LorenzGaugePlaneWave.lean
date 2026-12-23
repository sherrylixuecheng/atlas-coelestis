import Coelestis.Electromagnetism.LorenzGaugePlaneWave

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

example : (∑ i : Fin 1, lorenzSign i * (1 : ℝ) ^ 2) ≠ 0 := by
  norm_num [Fin.sum_univ_one, lorenzSign]

example : lorenzPartial (fun x : Fin 1 → ℝ => Real.sin (x 0)) 0 0 = 1 := by
  simp [lorenzPartial, Pi.smul_apply]

/-- The non-null wave vector `k = (1, 2)` in two dimensions has `k² = -1 + 4 = 3`. -/
private theorem nonNull_12 : (∑ i : Fin 2, lorenzSign i * (![1, 2] : Fin 2 → ℝ) i ^ 2) = 3 := by
  norm_num [Fin.sum_univ_two, lorenzSign]

/-- Non-vacuity: the mode with `k = (1, 2)` and polarization `a = (1, 0)` satisfies the
non-null hypothesis, so its gauge-transformed potential is divergence-free everywhere. -/
example :=
  lorenz_gauge_nonnul_mode (![1, 2] : Fin 2 → ℝ) ![1, 0] (by rw [nonNull_12]; norm_num)

end Coelestis.Electromagnetism
