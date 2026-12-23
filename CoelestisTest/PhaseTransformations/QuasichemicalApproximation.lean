import Coelestis.PhaseTransformations.QuasichemicalApproximation

/-!
# PT-21 · Tests for Guggenheim's quasichemical approximation

1. **The hypotheses can hold together**: `z = 4`, `kT = 1`, `x = 1/2` and the pair counts
   `n_AA = n_BB = n_AB = 2/3` per site satisfy `0 < z`, `x ∈ (0, 1)`, both pair balances
   `z x = 2 n_AA + n_AB`, `z (1 − x) = 2 n_BB + n_AB` and positivity.
2. **Known answer (explicit solution)**: for `Ω = 4 ln 2`, `z = 4`, `kT = 1` one has
   `η = exp(2 ln 2) = 4`, and at `x = 1/2`, `β = √(1 + 3) = 2`, so `q = (1/2)/3 = 1/6`, i.e.
   `n_AB = 2/3`. Directly: `q² η = 4/36 = 1/9 = (1/2 − 1/6)²`.
3. **Known answer (equilibrium condition)**: these counts satisfy Guggenheim's condition
   `n_AB² = 4 n_AA n_BB exp(−2Ω/(z kT))`, i.e. `4/9 = 4 · (4/9) · (1/4)`, both through the
   headline theorem and by direct arithmetic.
4. **Ordering**: for this `Ω > 0`, `q = 1/6 < 1/4 = x(1 − x)`.
5. **Known answer (z → ∞)**: at `x = 1/2` the pair fraction tends to `1/4`, and the mixing energy
   plus the ideal entropy term tends to PT-09's `f(1/2) = Ω/4 − kT ln 2`.
6. **Critical temperature, known answer**: for `z = 4`, `kT_c = Ω/(4 ln 2)`,
   `exp(Ω/(4 kT_c)) = 2` and `β(1/2) = 2` at `kT_c`.
7. **Critical temperature, hypotheses hold together**: `z = 4`, `Ω = 1`, `kT = kT_c(4, 1) > 0`
   satisfy the hypotheses of `qcFreeEnergy_critical_iff_kT`, so `F''(1/2) = 0` there.
8. **Known answer (no interaction)**: for `Ω = 0`, `F''(1/2) = 4 kT`, the ideal-solution value
   `kT/(x(1 − x))` at `x = 1/2`.
9. **Known answer (z → ∞)**: `kT_c(z, 1) → 1/2`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set Filter Topology

private theorem qcEta_val : qcEta 4 (4 * Real.log 2) 1 = 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold qcEta
  rw [show 2 * (4 * Real.log 2) / (4 * 1) = Real.log 4 by rw [h4]; ring,
    Real.exp_log (by norm_num)]

private theorem qcBeta_val : qcBeta 4 (4 * Real.log 2) 1 (1 / 2) = 2 := by
  unfold qcBeta
  rw [qcEta_val, show (1 + 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (4 - 1)) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 2: the explicit solution at `Ω = 4 ln 2`, `z = 4`, `kT = 1`, `x = 1/2` is `q = 1/6`. -/
private theorem qcPairFraction_val : qcPairFraction 4 (4 * Real.log 2) 1 (1 / 2) = 1 / 6 := by
  unfold qcPairFraction
  rw [qcBeta_val]
  norm_num

/-- Test 1: the hypotheses of `quasichemical_equilibrium_iff` hold together. -/
example : (0 : ℝ) < 4 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
    (4 : ℝ) * (1 / 2) = 2 * (2 / 3) + 2 / 3 ∧ (4 : ℝ) * (1 - 1 / 2) = 2 * (2 / 3) + 2 / 3 ∧
    (0 : ℝ) < 2 / 3 := by
  norm_num

/-- Test 2 (direct): `q = 1/6` satisfies `q² η = (x − q)(1 − x − q)` with `η = 4`. -/
example : (1 / 6 : ℝ) ^ 2 * 4 = (1 / 2 - 1 / 6) * (1 - 1 / 2 - 1 / 6) := by norm_num

/-- Test 3 (via the headline theorem): the counts `2/3, 2/3, 2/3` satisfy Guggenheim's
condition, because `n_AB = 2/3 = z q`. -/
example : (2 / 3 : ℝ) ^ 2 =
    4 * (2 / 3) * (2 / 3) * Real.exp (-(2 * (4 * Real.log 2) / (4 * 1))) := by
  refine (quasichemical_equilibrium_iff (z := 4) (Ω := 4 * Real.log 2) (kT := 1) (x := 1 / 2)
    (nAA := 2 / 3) (nBB := 2 / 3) (nAB := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr ?_
  rw [qcPairFraction_val]
  norm_num

/-- Test 3 (direct arithmetic): `exp(−2 ln 2) = 1/4`, so `4 · (4/9) · (1/4) = 4/9`. -/
example : (2 / 3 : ℝ) ^ 2 =
    4 * (2 / 3) * (2 / 3) * Real.exp (-(2 * (4 * Real.log 2) / (4 * 1))) := by
  have h : Real.exp (-(2 * (4 * Real.log 2) / (4 * 1))) = 1 / 4 := by
    have hη := qcEta_val
    unfold qcEta at hη
    rw [Real.exp_neg, hη]
    norm_num
  rw [h]
  norm_num

/-- Test 4: for `Ω = 4 ln 2 > 0` there are fewer AB pairs than at random, `1/6 < 1/4`. -/
example : qcPairFraction 4 (4 * Real.log 2) 1 (1 / 2) < 1 / 2 * (1 - 1 / 2) :=
  qcPairFraction_lt_random (by norm_num) (by norm_num)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)

example : (1 / 6 : ℝ) < 1 / 2 * (1 - 1 / 2) := by norm_num

/-- Test 5: as `z → ∞` the pair fraction at `x = 1/2` tends to `1/4`. -/
example (Ω kT : ℝ) : Tendsto (fun z => qcPairFraction z Ω kT (1 / 2)) atTop (𝓝 (1 / 4)) := by
  have h := tendsto_qcPairFraction_atTop Ω kT (1 / 2)
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at h
  exact h

/-- Test 5: the limit at `x = 1/2` is PT-09's `f(1/2) = Ω/4 − kT ln 2`. -/
example (Ω kT : ℝ) :
    Tendsto (fun z => qcMixingEnergy z Ω kT (1 / 2) +
        kT * (1 / 2 * Real.log (1 / 2) + (1 - 1 / 2) * Real.log (1 - 1 / 2)))
      atTop (𝓝 (Ω / 4 - kT * Real.log 2)) := by
  have h := tendsto_qcMixingEnergy_regularSolution Ω kT (1 / 2)
  have hv : regularSolutionFreeEnergy Ω kT (1 / 2) = Ω / 4 - kT * Real.log 2 := by
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [regularSolutionFreeEnergy, h2, one_div, Real.log_inv]
    ring
  rw [hv] at h
  exact h


/-- Test 6: for `z = 4` the closed form is `kT_c = Ω/(4 ln 2)`. -/
example (Ω : ℝ) : qcCriticalKT 4 Ω = Ω / (4 * Real.log 2) := by
  unfold qcCriticalKT
  rw [show (4 : ℝ) / (4 - 2) = 2 by norm_num]

/-- Test 6: for `z = 4`, `exp(Ω/(4 kT_c)) = z/(z − 2) = 2`. -/
example (Ω : ℝ) (hΩ : 0 < Ω) : Real.exp (Ω / (4 * qcCriticalKT 4 Ω)) = 2 := by
  rw [exp_qcCriticalKT (by norm_num) hΩ]
  norm_num

/-- Test 6: for `z = 4`, Guggenheim's `β` at `x = 1/2` and `kT = kT_c` equals `2`. -/
example (Ω : ℝ) (hΩ : 0 < Ω) : qcBeta 4 Ω (qcCriticalKT 4 Ω) (1 / 2) = 2 := by
  rw [qcBeta_half_qcCriticalKT (by norm_num) hΩ]
  norm_num

/-- Test 7: the hypotheses of `qcFreeEnergy_critical_iff_kT` hold together at `z = 4`, `Ω = 1`,
`kT = kT_c(4, 1)`, and there `F''(1/2) = 0`. -/
example : (2 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ 0 < qcCriticalKT 4 1 ∧
    deriv (deriv (qcFreeEnergy 4 1 (qcCriticalKT 4 1))) (1 / 2) = 0 := by
  have hpos : 0 < qcCriticalKT 4 1 := qcCriticalKT_pos (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, hpos, ?_⟩
  exact (qcFreeEnergy_critical_iff_kT (by norm_num) (by norm_num) hpos).mpr rfl

/-- Test 8: without interaction `F''(1/2) = 4 kT`, as for the ideal solution. -/
example (z kT : ℝ) (hz : 0 < z) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z 0 kT)) (1 / 2) = 4 * kT := by
  rw [deriv_deriv_qcFreeEnergy_half hz hkT, zero_div, Real.exp_zero]
  ring

/-- Test 9: as `z → ∞`, `kT_c(z, 1) → 1/2`. -/
example : Tendsto (fun z => qcCriticalKT z 1) atTop (𝓝 (1 / 2)) :=
  tendsto_qcCriticalKT_atTop 1

end Coelestis.PhaseTransformations.Test
