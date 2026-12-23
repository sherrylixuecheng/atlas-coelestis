import Coelestis.SolidElectronic.WannierStark

/-!
# Tests for BS-24 · Wannier–Stark ladder and Bloch oscillations of a tight-binding chain

1. **The hypotheses can hold together**: with `E₀ = 0`, `t = 1`, `Δ = 1`, `ħ = 1` (so `Δ ≠ 0`,
   `ħ ≠ 0`; equivalently `e = F = a = 1`) the eigenvalue equation, the Bloch-period phase and
   the return of a superposition all apply.
2. **Known answer, no hopping**: for `t = 0` the Wannier–Stark state centred on `n` is the site
   state `δₘₙ` (in particular it is nonzero), and the diagonal Hamiltonian, computed by hand,
   gives energy `E₀ + nΔ` on it.
3. **Known answer, ladder and period**: `E₃ = 3` for `E₀ = 0`, `Δ = 1`; the spacing is `Δ`; and
   `T = 2πħ/Δ = 1` for `ħ = 1`, `Δ = 2π`.
-/

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic

/-- Test 1: the eigenvalue equation applies with `E₀ = 0`, `t = Δ = 1`. -/
example (n m : ℤ) :
    starkHamiltonian 0 1 1 (starkState 1 1 n) m = (starkEnergy 0 1 n : ℂ) * starkState 1 1 n m :=
  starkHamiltonian_starkState 0 1 1 one_ne_zero n m

/-- Test 1: the same in physical parameters `e = F = a = 1`. -/
example (n m : ℤ) :
    starkHamiltonian 0 1 (1 * 1 * 1) (starkState 1 (1 * 1 * 1) n) m =
      ((0 + (n : ℝ) * (1 * 1 * 1) : ℝ) : ℂ) * starkState 1 (1 * 1 * 1) n m :=
  wannierStark_ladder 0 1 1 1 1 (by norm_num) n m

/-- Test 1: with `ħ = Δ = 1` and `E₀ = 0` every rung's phase is `1` after one Bloch period. -/
example (n : ℤ) : starkPhase 0 1 1 n (blochPeriod 1 1) = 1 :=
  starkPhase_blochPeriod_eq_one 1 1 one_ne_zero one_ne_zero n

/-- Test 1: a two-level superposition returns after one Bloch period. -/
example (τ : ℝ) (m : ℤ) :
    starkEvolve 0 1 1 1 {0, 1} (fun _ => 1) (τ + blochPeriod 1 1) m =
      starkEvolve 0 1 1 1 {0, 1} (fun _ => 1) τ m :=
  starkEvolve_blochPeriod_return 1 1 1 one_ne_zero one_ne_zero _ _ τ m

/-- Test 2: without hopping the state centred on `n` is `1` on site `n` ... -/
example (Δ : ℝ) (n : ℤ) : starkState 0 Δ n n = 1 := by
  rw [starkState_zero_hopping, if_pos rfl]

/-- ... and `0` elsewhere. -/
example (Δ : ℝ) : starkState 0 Δ 2 5 = 0 := by
  rw [starkState_zero_hopping, if_neg (by decide)]

/-- Test 2: the diagonal (`t = 0`) Hamiltonian computed by hand on the site state `δ₂` with
`E₀ = 1`, `Δ = 3` returns `1 + 2·3 = 7` on site 2. -/
example : starkHamiltonian 1 0 3 (fun k => if k = 2 then 1 else 0) 2 = 7 := by
  norm_num [starkHamiltonian]

/-- Test 2: consistency of the two: the hand-computed value agrees with the ladder energy. -/
example : (starkEnergy 1 3 2 : ℂ) * starkState 0 3 2 2 = 7 := by
  rw [starkState_zero_hopping, if_pos rfl, starkEnergy]
  norm_num

/-- Test 3: the third rung of the ladder with `E₀ = 0`, `Δ = 1` is `3`. -/
example : starkEnergy 0 1 3 = 3 := by
  norm_num [starkEnergy]

/-- Test 3: the ladder spacing is `Δ`. -/
example : starkEnergy 2 5 7 - starkEnergy 2 5 6 = 5 := by
  norm_num [starkEnergy]

/-- Test 3: with `ħ = 1` and `Δ = 2π` the Bloch period is `1`. -/
example : blochPeriod 1 (2 * Real.pi) = 1 := by
  rw [blochPeriod, mul_one]
  exact div_self (by positivity)

end Coelestis.SolidElectronic.Test
