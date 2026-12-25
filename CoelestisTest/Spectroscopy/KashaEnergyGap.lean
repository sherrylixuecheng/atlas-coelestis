import Coelestis.Spectroscopy.KashaEnergyGap

/-! Concrete rate-competition and accepting-mode checks for SP-10. -/

namespace Coelestis.Spectroscopy

-- With an internal-conversion rate of 20 and a lowest-state emission yield of 1/2,
-- exactly one eleventh of the photons are emitted from the higher state.
example : higherStatePhotonFraction 1 20 (1 / 2) = 1 / 11 := by
  norm_num [higherStatePhotonFraction]

example : higherStatePhotonFraction 1 20 (1 / 2) ≤ (1 / 10 : ℝ) / (1 + 1 / 10) := by
  exact kasha_higherStatePhotonFraction_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

-- The gap-independent multiplier is 2, and the gap and accepting-mode displacement
-- give log(x / S) = 4. This tests both the logarithmic exponent and the square-root prefactor.
example : weakCouplingGapRate 2 (4 / Real.exp 4) 4 = Real.exp (-12) := by
  have hExp := (Real.exp_pos 4).ne'
  have hRatio : (4 : ℝ) / (4 / Real.exp 4) = Real.exp 4 := by
    field_simp
  have hSqrt : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [weakCouplingGapRate, hRatio, Real.log_exp, hSqrt]
  norm_num

example : weakCouplingGapRate 2 (4 / Real.exp 4) 5 < weakCouplingGapRate 2 (4 / Real.exp 4) 4 := by
  apply weakCouplingGapRate_lt (by norm_num) (by positivity) _ (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos 4), mul_comm (4 : ℝ) (Real.exp 4)]
  have hExp : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
  exact mul_le_mul_of_nonneg_right hExp (by norm_num)

end Coelestis.Spectroscopy

/-!
## SP-10 tests: energy-gap law from Poisson Franck–Condon factors

With displacement `d = 1` the Huang–Rhys factor is `S = 1/2`.
Known answer: the 0–0 Franck–Condon factor is `e^{−1/2}`.
Non-vacuity: the hypotheses of the monotone and exponential forms hold at `N = 1`.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy.SP10

open Coelestis.Spectroscopy Coelestis.VibrationRotation

/-- Known answer: `|⟨0|0⟩|² = e^{−S}` with `S = 1/2`. -/
example : fcFactor 1 0 = Real.exp (-(1 / 2)) := by
  rw [fcFactor_eq_poisson]
  norm_num [huangRhys]

/-- Non-vacuity of the monotone form: a gap of two quanta decays more slowly than one. -/
example : franckCondonGapRate 1 1 (1 + 1) < franckCondonGapRate 1 1 1 :=
  franckCondonGapRate_succ_lt one_pos one_ne_zero (by norm_num [huangRhys])

/-- Non-vacuity of the exponential form at `N = 1`. -/
example : franckCondonGapRate 1 1 1 ≤ 1 * Real.exp (-huangRhys 1) *
    Real.exp (-(((1 : ℕ) : ℝ) * (Real.log (((1 : ℕ) : ℝ) / huangRhys 1) - 1))) :=
  franckCondonGapRate_le_englmanJortner zero_le_one one_ne_zero one_pos

end CoelestisTest.Spectroscopy.SP10

namespace CoelestisTest.Spectroscopy.SP10Stirling

open Coelestis.Spectroscopy Coelestis.VibrationRotation

-- SP-10.5 known answer: at a gap of one quantum the Franck–Condon rate divided by the
-- Englman–Jortner expression is `√(2π) (1/e) / 1! = √(2π)/e`.
example : franckCondonGapRate 1 1 1 /
    weakCouplingGapRate (1 * Real.exp (-huangRhys 1) / Real.sqrt (2 * Real.pi))
      (huangRhys 1) 1 = Real.sqrt (2 * Real.pi) / Real.exp 1 := by
  have h := franckCondonGapRate_div_weakCouplingGapRate (C := 1) (d := 1) (N := 1)
    one_ne_zero one_ne_zero one_pos
  rw [Nat.cast_one] at h
  rw [h]
  simp [div_eq_mul_inv]

-- SP-10.6 non-vacuity: for `C = 1`, `d = 1` (S = 1/2) the ratio tends to 1.
example : Filter.Tendsto (fun N : ℕ => franckCondonGapRate 1 1 N /
    weakCouplingGapRate (1 * Real.exp (-huangRhys 1) / Real.sqrt (2 * Real.pi))
      (huangRhys 1) N) Filter.atTop (nhds 1) :=
  franckCondonGapRate_tendsto_weakCouplingGapRate one_ne_zero one_ne_zero

end CoelestisTest.Spectroscopy.SP10Stirling
