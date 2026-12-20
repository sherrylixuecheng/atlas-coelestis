import Coelestis.CondensedMatter.KronigPenneyBelowBarrier

/-! # Kronig–Penney below the barrier: zero-width barrier and sample parameters. -/

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter Filter Topology

/-- Known answer: with zero barrier width the discriminant is the free-well value `cos(αa)`. -/
example (α β a : ℝ) : kpBelowBarrierDiscriminant α β a 0 = Real.cos (α * a) := by
  simp [kpBelowBarrierDiscriminant]

/-- Known answer: at `β = α` the mixing term vanishes. -/
example (α a b : ℝ) :
    kpBelowBarrierDiscriminant α α a b = Real.cos (α * a) * Real.cosh (α * b) := by
  simp [kpBelowBarrierDiscriminant]

/-- Witness: `m = ħ = E = 1`, `V0 = 2` satisfy every hypothesis of the band condition. -/
example (a b k : ℝ) :
    (Real.cos (k * (a + b)) =
        (kpBelowBarrierCellTransfer (kpWellWaveNumber 1 1 1)
          (kpBarrierDecayConstant 1 1 2 1) a b).trace / 2) ↔
      Real.cos (k * (a + b)) =
        kpBelowBarrierDiscriminant (kpWellWaveNumber 1 1 1)
          (kpBarrierDecayConstant 1 1 2 1) a b :=
  kpBelowBarrier_band_condition one_pos one_pos one_pos one_lt_two a b k

/-- Witness: the fixed-strength delta limit at `α = a = P = 1`. -/
example :
    Tendsto (fun b : ℝ => kpBelowBarrierDiscriminant 1
        (Real.sqrt (2 * 1 / (1 * b) - 1 ^ 2)) 1 b) (𝓝[>] 0)
      (𝓝 (Real.cos (1 * 1) + 1 * (Real.sin (1 * 1) / (1 * 1)))) :=
  kpBelowBarrier_delta_limit_fixed_strength one_pos one_pos

/-- Witness: the continuation identity at unit parameters. -/
example : kpAboveBarrierDiscriminantC (1 : ℝ) (1 : ℝ) (((1 : ℝ) : ℂ) * Complex.I) (1 : ℝ) =
    ((kpBelowBarrierDiscriminant 1 1 1 1 : ℝ) : ℂ) :=
  kpAboveBarrier_continuation 1 1 1 1 one_ne_zero one_ne_zero

end CoelestisTest.CondensedMatter
