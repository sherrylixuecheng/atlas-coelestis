import Coelestis.ParticlePhysics.FroissartEllipticKernel

/-! Tests for `FroissartEllipticKernel` (PP-21).

Known answers: the kernel is `P₀ = 1` and `P₁(cosh a) = cosh a` (the `cos θ` term integrates to
zero over `[0, π]`).
Witness: at `a = 1`, the positive coefficients `A 0 = 2`, `A 1 = 3` on `L = {0, 1}` have elliptic
sum exactly `M = 2 + 3 cosh 1`, so the cap holds and the theorem bounds `A 1 = 3` by
`3M / (cosh 1 + sinh 1 / 2)`. -/

set_option autoImplicit false

open Coelestis.ParticlePhysics

example : ellipticLegendreKernel 0 9 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_ne_zero, smul_eq_mul]

private lemma kernel_zero (a : ℝ) : ellipticLegendreKernel a 0 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_ne_zero]

private lemma kernel_one (a : ℝ) : ellipticLegendreKernel a 1 = Real.cosh a := by
  rw [ellipticLegendreKernel]
  simp only [pow_one]
  rw [intervalIntegral.integral_add (f := fun _ => Real.cosh a)
    (g := fun θ => Real.sinh a * Real.cos θ) intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
  simp

/-- Witness of the lower bound at `l = 1`, consistent with the known value `cosh 1`. -/
example : (Real.cosh 1 + Real.sinh 1 / 2) ^ 1 / 3 ≤ Real.cosh 1 := by
  have h := elliptic_legendre_lower 1 zero_le_one 1
  rwa [kernel_one] at h

/-- Witness: a concrete positive partial-wave sum at its cap bounds the coefficient. -/
example : (3 : ℝ) ≤ 3 * (2 + 3 * Real.cosh 1) / (Real.cosh 1 + Real.sinh 1 / 2) ^ 1 := by
  have h := froissart_elliptic_coefficient 1 (2 + 3 * Real.cosh 1) zero_le_one {0, 1}
    (fun l => if l = 0 then 2 else 3)
    (by intro l _; split <;> norm_num)
    (by
      rw [Finset.sum_pair (by norm_num), kernel_zero, kernel_one]
      norm_num)
    1 (by simp)
  simpa using h
