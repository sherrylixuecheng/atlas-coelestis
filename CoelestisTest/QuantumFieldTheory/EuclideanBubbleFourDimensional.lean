import Coelestis.QuantumFieldTheory.EuclideanBubbleFourDimensional

/-! QF-32 · Known answer at zero external momentum, and a point between the normal threshold
`(1+1)² = 4` and the regulator threshold `(2+2)² = 16` where the cut statement applies. -/

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory MeasureTheory Set Filter
open scoped Topology

/-- At `p = 0` with `m₁ = m₂ = 1` and `M = 2` the regulated bubble is `π² log 4`. -/
example : ∫ ℓ, euclideanBubblePV 1 1 2 0 ℓ = Real.pi ^ 2 * Real.log 4 := by
  rw [(euclidean_bubble_pauli_villars 1 1 2 one_pos one_pos two_pos 0).2]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => Real.log 4) (fun x _ => by
    simp only [unequalBubbleDenominator, norm_zero]
    congr 1
    ring)]
  simp

/-- The cut statement applies at `s = 5`: the jump tends to `4π² i ρ(√5)`. -/
example : Tendsto (fun ε : ℝ => pvBubbleParam 1 1 2 5 ε - pvBubbleParam 1 1 2 5 (-ε))
    (𝓝[>] 0) (𝓝 ((4 * Real.pi ^ 2 : ℂ) * Complex.I *
      (unequalCutDensity 1 1 (Real.sqrt 5) : ℂ))) :=
  (euclidean_bubble_cut 1 1 2 one_pos one_pos two_pos).2 5 (by norm_num) (by norm_num)

end CoelestisTest.QuantumFieldTheory
