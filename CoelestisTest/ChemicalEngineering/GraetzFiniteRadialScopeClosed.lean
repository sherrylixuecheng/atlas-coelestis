import Coelestis.ChemicalEngineering.GraetzFiniteRadialScopeClosed

set_option autoImplicit false

open Coelestis.ChemicalEngineering

/- A concrete zero profile witnesses compatibility of the endpoint/PDE
   hypotheses, while the second check fixes the trial normalization used by
   the finite-mode bound. -/
example :
    (∫ r in (0 : ℝ)..1, r * (0 : ℝ)^2) =
        0 * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (0 : ℝ)^2) ∧
      (0 : ℝ)^2 ≤ 8 := by
  exact graetz_finite_radial_scope_closed (fun _ : ℝ => 0) (fun _ => 0) (fun _ => 0) 0
    continuous_const continuous_const
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by intro r hr; simp)
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by simp) (by simp)
    (by
      rw [graetz_polynomial_trial_integrals.1]
      norm_num)

example :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) = 1 / 8 ∧
    (∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) = 1 :=
  graetz_polynomial_trial_integrals.symm
