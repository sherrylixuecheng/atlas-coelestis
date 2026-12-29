import Coelestis.CondensedMatter.TKNNTwoBandChernInteger

set_option autoImplicit false
open Coelestis.CondensedMatter

/-- Non-vacuity: the constant texture `(1, 0, 0)` satisfies every hypothesis
with the split at `s = π`. -/
example : ∃ C : ℤ, (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    haldaneTextureCurvature (fun _ => 1) (fun _ => 0) (fun _ => 0) (x, y)) =
      2 * Real.pi * C :=
  texture_berry_flux_integer_of_chart_split _ _ _ contDiff_const contDiff_const contDiff_const
    (fun _ => by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    Real.pi Real.pi_pos.le (by linarith [Real.pi_pos]) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)

/-- Known answer: the curvature of a constant texture vanishes. -/
example (k : ℝ × ℝ) :
    haldaneTextureCurvature (fun _ => 1) (fun _ => 0) (fun _ => 0) k = 0 := by
  simp [haldaneTextureCurvature, haldanePartial, haldane_occupied_curvature_formula]

/-- Known answer: the unit circle `t ↦ exp(it)` has winding integer exactly `1`. -/
example : ∃ n : ℤ, n = 1 ∧ (∫ t in (0 : ℝ)..(2 * Real.pi),
    (Complex.I * Complex.exp (t * Complex.I)) / Complex.exp (t * Complex.I)) =
      n * (2 * Real.pi * Complex.I) := by
  obtain ⟨n, hn⟩ := closed_curve_log_deriv_integer (fun t : ℝ => Complex.exp (t * Complex.I))
    (fun t => Complex.I * Complex.exp (t * Complex.I)) (2 * Real.pi)
    (fun t => by
      have h := (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
      convert h using 1
      push_cast
      ring)
    (by fun_prop) (fun t => Complex.exp_ne_zero _)
    (by
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      push_cast
      exact Complex.exp_two_pi_mul_I)
  have hval : (∫ t in (0 : ℝ)..(2 * Real.pi),
      (Complex.I * Complex.exp (t * Complex.I)) / Complex.exp (t * Complex.I)) =
        2 * Real.pi * Complex.I := by
    simp only [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), intervalIntegral.integral_const,
      sub_zero, Complex.real_smul]
    push_cast
    ring
  refine ⟨n, ?_, hn⟩
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (n : ℂ) * (2 * Real.pi * Complex.I) = 1 * (2 * Real.pi * Complex.I) := by
    rw [← hn, hval, one_mul]
  exact_mod_cast mul_right_cancel₀ hne h1
