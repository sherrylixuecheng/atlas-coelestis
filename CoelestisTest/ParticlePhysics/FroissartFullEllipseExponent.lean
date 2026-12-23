import Coelestis.ParticlePhysics.FroissartFullEllipseExponent

/-! PP-21 · The zero wave has unit kernel and nonnegative unit amplitude. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

private theorem zeroKernel : ellipticLegendreKernel 0 0 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_pos.ne']

example : 1 / (2 * Real.pi) ≤ ellipticLegendreKernel 0 0 := by
  simpa using elliptic_legendre_full_exponent 0 le_rfl 0

example : (1 : ℝ) ≤ 2 * Real.pi := by
  have h := froissart_ellipse_full_exponent 0 1 le_rfl ({0} : Finset ℕ) (fun _ => 1)
    (fun _ _ => by norm_num) (by simp [zeroKernel]) 0 (by simp)
  simpa using h

/-! Known answers at positive ellipse parameter: the l = 0 kernel is 1 and the
l = 1 kernel is cosh a (the average of cosh a + sinh a cos θ over [0, π]). -/

private theorem kernelZero (a : ℝ) : ellipticLegendreKernel a 0 = 1 := by
  simp [ellipticLegendreKernel, Real.pi_pos.ne']

private theorem kernelOne (a : ℝ) : ellipticLegendreKernel a 1 = Real.cosh a := by
  unfold ellipticLegendreKernel
  simp only [pow_one]
  have hAdd := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0)
    (b := Real.pi) (f := fun _ : ℝ => Real.cosh a)
    (g := fun θ : ℝ => Real.sinh a * Real.cos θ) intervalIntegrable_const
    ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
  rw [hAdd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
  simp [Real.pi_ne_zero] <;> field_simp

/-- At a = 1 and l = 1 the lower envelope reads e / (2π√2) ≤ cosh 1. -/
example : Real.exp 1 / (2 * Real.pi * Real.sqrt 2) ≤ Real.cosh 1 := by
  have h := elliptic_legendre_full_exponent 1 zero_le_one 1
  rw [kernelOne] at h
  norm_num at h
  exact h

/-- Two partial waves l = 0, 1 with unit amplitudes at a = 1: the cap is
1 + cosh 1 and the l = 1 coefficient obeys the exponential estimate. -/
example : (1 : ℝ) ≤ (2 * Real.pi * Real.sqrt (((1 : ℕ) : ℝ) + 1)) * (1 + Real.cosh 1) *
    Real.exp (-(1 * ((1 : ℕ) : ℝ))) := by
  have hCap : (∑ l ∈ ({0, 1} : Finset ℕ), (fun _ : ℕ => (1 : ℝ)) l *
      ellipticLegendreKernel 1 l) ≤ 1 + Real.cosh 1 := by
    rw [Finset.sum_pair (by norm_num)]
    simp [kernelZero, kernelOne]
  exact froissart_ellipse_full_exponent 1 (1 + Real.cosh 1) zero_le_one {0, 1}
    (fun _ => 1) (fun _ _ => zero_le_one) hCap 1 (by simp)

end Coelestis.ParticlePhysics
