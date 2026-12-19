import Coelestis.QuantumFieldTheory.WardWilsonWeightedPath

/-! A two-configuration loop interaction gives unequal weights and a nonzero partition function. -/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

private def twoKernel (s : Fin 2) (_ _ : Fin 2) : ℂ := if s = 0 then 1 else 2

example : 0 < ∑ s, wardWilsonWeight 1 [(0, [1])] (twoKernel s) :=
  ward_wilson_partition_pos 1 [(0, [1])] twoKernel

example :
    wardWilsonAverage 1 [(0, [1])] twoKernel 0 1 [] =
      ((Real.exp 1 : ℂ) + 2 * (Real.exp 4 : ℂ)) /
        ((Real.exp 1 + Real.exp 4 : ℝ) : ℂ) := by
  norm_num [wardWilsonAverage, wardWilsonWeight, wardPathAmplitude, Fin.sum_univ_two,
    twoKernel] <;> congr 2 <;> ring

end Coelestis.QuantumFieldTheory
