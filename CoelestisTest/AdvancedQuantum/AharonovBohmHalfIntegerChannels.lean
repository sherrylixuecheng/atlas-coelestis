import Coelestis.AdvancedQuantum.AharonovBohmHalfIntegerChannels

/-! Known answers and a non-vacuity witness for the half-integer-order channels (`ν = 3/2`). -/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

/-- Known answer: `S_1(x) = sin x / x − cos x`, the order-`3/2` Riccati–Bessel function. -/
example (x : ℝ) : abRiccatiBessel 1 x = Real.sin x / x - Real.cos x := by
  simp only [abRiccatiBessel, abRiccatiForm]
  rw [show x - ((1 : ℕ) : ℝ) * Real.pi / 2 = x - Real.pi / 2 by push_cast; ring,
    Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  simp [abRiccatiCoeffs]
  ring

/-- Known answer: the Hankel ratio of order `3/2` is `e^{−2πi} = 1`. -/
example : abHankelRatio ((1 : ℕ) + 1 / 2) = 1 := by
  unfold abHankelRatio
  rw [show -((((Real.pi * (((1 : ℕ) : ℝ) + 1 / 2 + 1 / 2)) : ℝ)) : ℂ) * I =
      -(2 * (Real.pi : ℂ) * I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I,
    inv_one]

/-- The hypotheses of `ab_half_integer_regular_unique` hold together at `n = 1`, `k = 1`
for the regular profile `r^{−1/2} S_1(r)`. -/
example :
    let f : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel 1 (1 * x)
    (∀ r, 0 < r → DifferentiableAt ℝ f r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) ∧
    (∀ r, 0 < r → abRadialKinetic (((1 : ℕ) : ℝ) + 1 / 2) f r = (1 : ℝ) ^ 2 * r ^ 2 * f r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) := by
  intro f
  have hS1 : ∀ x, abRiccatiBessel 1 x = Real.sin x / x - Real.cos x := fun x => by
    simp only [abRiccatiBessel, abRiccatiForm]
    rw [show x - ((1 : ℕ) : ℝ) * Real.pi / 2 = x - Real.pi / 2 by push_cast; ring,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    simp [abRiccatiCoeffs]
    ring
  have hfe : f = fun x => x ^ (-(1 / 2) : ℝ) * (Real.sin x / x - Real.cos x) := by
    funext x; simp [f, hS1]
  have hC : ContDiffOn ℝ 2 f (Ioi 0) := by
    rw [hfe]
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact ((Real.contDiffAt_rpow_const_of_ne hx0).mul
      ((Real.contDiff_sin.contDiffAt.div contDiffAt_id hx0).sub
        Real.contDiff_cos.contDiffAt)).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ⟨1, fun r hr hr1 => ?_⟩⟩
  · exact (hC.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · exact (hD.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · exact abRiccatiBessel_radial 1 one_pos hr
  · rw [hfe]
    have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have hq1 : Real.sqrt r ≤ 1 := by nlinarith
    have hrq : r ≤ Real.sqrt r := by nlinarith
    have h1 : Real.sin r / r ≤ 1 := by rw [div_le_one hr]; exact Real.sin_le hr.le
    have h2 : 1 - r ^ 2 / 6 ≤ Real.sin r / r := by
      rw [le_div_iff₀ hr]; nlinarith [Real.sin_gt_sub_cube hr]
    have hc := Real.one_sub_sq_div_two_le_cos (x := r)
    have hc1 := Real.cos_le_one r
    have hS : |Real.sin r / r - Real.cos r| ≤ Real.sqrt r := by
      rw [abs_le]; constructor <;> nlinarith
    show |r ^ (-(1 / 2) : ℝ) * (Real.sin r / r - Real.cos r)| ≤ 1
    rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, abs_mul, abs_inv, abs_of_pos hq,
      inv_mul_le_iff₀ hq, mul_one]
    exact hS

end Coelestis.AdvancedQuantum
