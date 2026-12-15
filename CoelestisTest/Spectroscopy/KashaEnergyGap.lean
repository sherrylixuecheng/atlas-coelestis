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
