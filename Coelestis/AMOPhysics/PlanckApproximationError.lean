import PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans
import Mathlib.Tactic

/-!
# Relative errors of the blackbody approximations (AM-36)

Set the dimensionless frequency to `x = hν/(k_B T)`, with strictly positive frequency and
temperature. The relative Rayleigh–Jeans excess, measured against Rayleigh–Jeans radiance,
is at most `x` for `x ≤ 1`. The relative Wien shortfall measured against Planck radiance
is exactly `exp (-x)`. The exponential remainder bound gives the former, and cancellation
of the identical spectral prefactors gives the latter. Both estimates are per unit frequency.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- At dimensionless frequency at most one, the relative Rayleigh–Jeans excess is at most x. -/
theorem planck_rayleigh_jeans_relative_error (B : BlackBody) (c : SpeedOfLight)
    (kB : BoltzmannConstant) (ν : Frequency) (hν : 0 < ν.val) (hT : 0 < (B.T : ℝ))
    (hx : Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) ≤ 1) :
    0 ≤ 1 - B.spectralRadiance c kB ν / B.rayleighJeans c kB ν ∧
    1 - B.spectralRadiance c kB ν / B.rayleighJeans c kB ν ≤
      Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) := by
  have hνr : 0 < (ν.val : ℝ) := NNReal.coe_pos.mpr hν
  have hc := c.val_pos
  have hk := kB.val_pos
  let x := Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ))
  have hx0 : 0 < x := div_pos (mul_pos Constants.h_pos hνr) (mul_pos hk hT)
  have he : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx0)
  have hRatio : B.spectralRadiance c kB ν / B.rayleighJeans c kB ν = x / (Real.exp x - 1) := by
    rw [BlackBody.spectralRadiance, ite_eq_left hν, BlackBody.rayleighJeans]
    change (2 * Constants.h * (ν.val : ℝ) ^ 3 / ((c : ℝ) ^ 2 * (Real.exp x - 1))) /
      (2 * (ν.val : ℝ) ^ 2 * (kB : ℝ) * (B.T : ℝ) / (c : ℝ) ^ 2) = x / (Real.exp x - 1)
    field_simp [he.ne', hc.ne', hk.ne', hT.ne', hνr.ne']
    exact (mul_div_cancel₀ _ (mul_ne_zero hk.ne' hT.ne')).symm
  have hLower : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hRemainder : Real.exp x - 1 - x ≤ x ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_pos hx0]))
  have hError : 1 - x / (Real.exp x - 1) = (Real.exp x - 1 - x) / (Real.exp x - 1) := by
    rw [sub_div, div_self he.ne']
  rw [hRatio, hError]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hLower) he.le
  · exact (div_le_iff₀ he).2 (hRemainder.trans (by nlinarith [mul_le_mul_of_nonneg_left hLower hx0.le]))

/-- The Wien radiance shortfall, relative to Planck radiance, is exactly exp(-x). -/
theorem planck_wien_relative_error (B : BlackBody) (c : SpeedOfLight)
    (kB : BoltzmannConstant) (ν : Frequency) (hν : 0 < ν.val) (hT : 0 < (B.T : ℝ)) :
    let x := Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ))
    let wien := 2 * Constants.h * (ν.val : ℝ) ^ 3 / (c : ℝ) ^ 2 * Real.exp (-x)
    1 - wien / B.spectralRadiance c kB ν = Real.exp (-x) := by
  dsimp only
  rw [BlackBody.spectralRadiance, ite_eq_left hν]
  have hνr : 0 < (ν.val : ℝ) := NNReal.coe_pos.mpr hν
  have hx0 := div_pos (mul_pos Constants.h_pos hνr) (mul_pos kB.val_pos hT)
  have hc := c.val_pos
  have he := (Real.exp_pos (Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)))).ne'
  rw [Real.exp_neg]
  field_simp [he, Constants.h_pos.ne', hc.ne', hνr.ne']
  ring

end Coelestis.AMOPhysics
