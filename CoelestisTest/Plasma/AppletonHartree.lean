import Coelestis.Plasma.AppletonHartree

set_option autoImplicit false

open Coelestis.Plasma
open scoped Matrix

example : (coldPlasmaWaveMatrix 1 1 3 0 1 2).det = 0 := by
  norm_num [coldPlasma_parallel]

example : ∃ E : Fin 3 → ℂ, E ≠ 0 ∧ coldPlasmaWaveMatrix 1 1 3 0 1 2 *ᵥ E = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (by norm_num [coldPlasma_parallel])
