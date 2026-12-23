import Coelestis.ParticlePhysics.FroissartEllipseChebyshev

section

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

example :
    ‖∮ z in C(0, 2), (0 : ℂ) / z^(3 + 1 : ℕ)‖ ≤ 0 := by
  simpa using froissart_laurent_contour (fun _ => 0) 2 0 (by norm_num)
    (by simp) 3

end Coelestis.ParticlePhysics

end

/-! # PP-21 · A bounded entire amplitude on the ellipse of radius two -/

section

set_option autoImplicit false
open Complex Metric Set

namespace Coelestis.ParticlePhysics

/-- The nonzero constant amplitude is admissible and the first normalized
angular mode is bounded by (1/2) at ellipse parameter (R=2). -/
example : ‖froissartAngularMode (fun _ => 1) 1‖ ≤ (1 / 2 : ℝ) := by
  have hAn : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ))
      (froissartJoukowski '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :=
    fun _ _ => analyticAt_const
  have h := froissart_angular_mode_ellipse_bound (fun _ => 1) 2 1 (by norm_num)
    hAn (by intro z hz; simp) 1
  simpa using h

/-- A zero amplitude has zero Chebyshev coefficients at all indices. -/
example (n : ℕ) : froissartChebyshevMode (fun _ => 0) n = 0 := by
  simp [froissartChebyshevMode, froissartAngularMode]

end Coelestis.ParticlePhysics

end

/-! # Non-constant amplitude f(w) = w: first mode 1/2, Chebyshev coefficient 1 -/

section

set_option autoImplicit false
open Complex Metric Set

namespace Coelestis.ParticlePhysics

/-- The identity amplitude has first normalized angular mode 1/2, because
e^{-it} cos t = 1/2 + e^{-2it}/2 and the oscillating part integrates to zero. -/
private theorem identityMode_one : froissartAngularMode (fun w => w) 1 = 1 / 2 := by
  have key : ∀ t : ℝ, Complex.exp (-((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) *
      ((Real.cos t : ℝ) : ℂ) = 1 / 2 + Complex.exp ((-2 * Complex.I) * t) / 2 := by
    intro t
    have hc : ((Real.cos t : ℝ) : ℂ) =
        (Complex.exp (t * Complex.I) + Complex.exp (-t * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, ← Complex.two_cos]
      ring
    have e1 : Complex.exp (-((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    have e2 : Complex.exp (-((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (-t * Complex.I) = Complex.exp ((-2 * Complex.I) * t) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [hc]
    linear_combination e1 / 2 + e2 / 2
  have hc0 : (-2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  have hPeriod : Complex.exp ((-2 * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-2, by push_cast; ring⟩
  unfold froissartAngularMode
  simp only [key]
  have hAdd := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0)
    (b := 2 * Real.pi) (f := fun _ : ℝ => (1 / 2 : ℂ))
    (g := fun t : ℝ => Complex.exp (-2 * Complex.I * t) / 2) intervalIntegrable_const
    (((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).div_const 2).intervalIntegrable _ _)
  rw [hAdd, intervalIntegral.integral_const, intervalIntegral.integral_div,
    integral_exp_mul_complex hc0, hPeriod]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp

/-- The doubled real part gives Chebyshev coefficient 1, matching f(x) = x = T₁(x). -/
example : froissartChebyshevMode (fun w => w) 1 = 1 := by
  rw [froissartChebyshevMode, identityMode_one]
  norm_num

/-- On |z| = 2 the Joukowski image has modulus at most (2 + 1/2)/2 = 5/4, so the
nonzero first mode 1/2 obeys the ellipse bound M/R = 5/8. -/
example : ‖froissartAngularMode (fun w => w) 1‖ = 1 / 2 ∧
    ‖froissartAngularMode (fun w => w) 1‖ ≤ (5 / 4 : ℝ) / 2 ^ 1 := by
  refine ⟨by rw [identityMode_one]; norm_num, ?_⟩
  have hAn : AnalyticOnNhd ℂ (fun w : ℂ => w)
      (froissartJoukowski '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :=
    fun _ _ => analyticAt_id
  have hCap : ∀ z ∈ sphere (0 : ℂ) 2, ‖froissartJoukowski z‖ ≤ (5 / 4 : ℝ) := by
    intro z hz
    have hz2 : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp hz
    have hAdd := norm_add_le z z⁻¹
    rw [norm_inv, hz2] at hAdd
    rw [froissartJoukowski, norm_div]
    norm_num
    linarith
  exact froissart_angular_mode_ellipse_bound (fun w => w) 2 (5 / 4) (by norm_num)
    hAn hCap 1

end Coelestis.ParticlePhysics

end
