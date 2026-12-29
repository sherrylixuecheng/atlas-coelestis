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

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace CoelestisTest.CondensedMatter.CD03Restore

open Matrix QuantumTheory.Models.KronigPenney Coelestis.CondensedMatter

/-- Non-vacuity: `ψ = cos`, `ψ' = -sin` solves `ψ'' = -ψ`, so the ODE theorem
applies on `[0, π]`. -/
example : ![Real.cos (0 + Real.pi), -Real.sin (0 + Real.pi)] =
    regionTransfer 1 Real.pi *ᵥ ![Real.cos 0, -Real.sin 0] :=
  kp_regionTransfer_of_ode (q := 1) (x₀ := 0) one_ne_zero Real.pi_pos
    (fun x _ => Real.hasDerivAt_cos x) (Real.continuous_sin.neg.continuousOn)
    (fun x _ => by convert (Real.hasDerivAt_sin x).neg using 1; simp)

/-- Known answer: `regionTransfer 1 π` sends `(1, 0)` to `(-1, 0)`. -/
example : regionTransfer 1 Real.pi *ᵥ ![1, 0] = ![-1, 0] := by
  ext i; fin_cases i <;> simp [regionTransfer, Matrix.mulVec, dotProduct]

/-- A regular square-well cell with `m = 1/2`, `ħ = 1`, unit widths and barrier
height one, on the energy window `[2, 3]`. -/
noncomputable def kpTestParams : Parameters where
  period := 2
  wellWidth := 1
  barrierWidth := 1
  barrierHeight := 1
  particleMass := 1 / 2
  hbar := 1
  energyMin := 2
  energyMax := 3

theorem kpTestParams_regular : kpTestParams.IsRegular where
  period_pos := by norm_num [kpTestParams]
  wellWidth_pos := by norm_num [kpTestParams]
  barrierWidth_pos := by norm_num [kpTestParams]
  widths_sum := by norm_num [kpTestParams]
  barrierHeight_nonneg := by norm_num [kpTestParams]
  particleMass_pos := by norm_num [kpTestParams]
  hbar_pos := by norm_num [kpTestParams]
  barrier_below_energyMin := by norm_num [kpTestParams]
  energyMin_lt_energyMax := by norm_num [kpTestParams]

/-- Known answer: with `m = 1/2`, `ħ = 1` the squared wave number is `E - V`. -/
example : waveNumber kpTestParams 1 5 ^ 2 = 4 := by
  rw [kp_waveNumber_sq kpTestParams kpTestParams_regular (by norm_num)]
  norm_num [kpTestParams]

/-- Non-vacuity of the phase hypothesis: the phase `π` is reached above the barrier. -/
example : ∃ E, kpTestParams.barrierHeight < E ∧
    wellWaveNumber kpTestParams E * kpTestParams.wellWidth +
      barrierWaveNumber kpTestParams E * kpTestParams.barrierWidth = 1 * Real.pi := by
  have h := kp_exists_energy_phase kpTestParams kpTestParams_regular 1 (by
    simp only [wellWaveNumber, waveNumber, wellPotential, kpTestParams]
    norm_num
    linarith [Real.two_le_pi])
  simpa using h

end CoelestisTest.CondensedMatter.CD03Restore
