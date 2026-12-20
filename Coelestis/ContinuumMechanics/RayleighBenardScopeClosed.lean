import Coelestis.ContinuumMechanics.RayleighBenardSineModes

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

/-! Scope-closed extraction of the free-free critical fundamental sine mode.
The horizontal wavenumber, vertical mode, stationary equations and plate data are
all supplied explicitly. This does not derive the Boussinesq reduction or a
complete initial-value stability theorem. -/

/-- The supplied nondimensional stationary equations have the critical
fundamental free-free sine solution at `k = π / √2` and
`Ra = 27 π^4 / 4`. -/
theorem rayleigh_benard_scope_closed_critical :
    let k := Real.pi / Real.sqrt 2
    let Ra := 27 * Real.pi ^ 4 / 4
    ∃ w θ : ℝ,
      w ≠ 0 ∧
      (∀ z : ℝ,
        rayleighBenardVertical k (rayleighBenardVertical k
            (rayleighBenardSine 1 w)) z =
          Ra * k ^ 2 * rayleighBenardSine 1 θ z ∧
        -rayleighBenardVertical k (rayleighBenardSine 1 θ) z =
          rayleighBenardSine 1 w z) ∧
      rayleigh_benard_sine_plate_conditions 1 w ∧
      rayleigh_benard_sine_plate_conditions 1 θ := by
  dsimp
  have hk : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have hcrit := rayleigh_benard_free_free_neutral_minimum
  dsimp at hcrit
  rcases hcrit with ⟨_, hRa⟩
  let q : ℝ := (Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2
  have hq : q ≠ 0 := by
    dsimp [q]
    positivity
  have hk2 : (Real.pi / Real.sqrt 2) ^ 2 ≠ 0 := sq_ne_zero.mpr (ne_of_gt hk)
  have hamps : q ^ 2 * q = (27 * Real.pi ^ 4 / 4) *
      (Real.pi / Real.sqrt 2) ^ 2 ∧ q * 1 = q := by
    refine ⟨?_, by ring⟩
    calc
      q ^ 2 * q = q ^ 3 := by ring
      _ = (q ^ 3 / (Real.pi / Real.sqrt 2) ^ 2) *
          (Real.pi / Real.sqrt 2) ^ 2 := by field_simp [hk2]
      _ = (27 * Real.pi ^ 4 / 4) * (Real.pi / Real.sqrt 2) ^ 2 := by
        rw [show q = (Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2 by rfl,
          hRa]
  refine ⟨q, 1, hq, ?_, rayleigh_benard_sine_plate_conditions 1 q,
    rayleigh_benard_sine_plate_conditions 1 1⟩
  exact (rayleigh_benard_sine_mode_iff 1 (by norm_num) _ _ q 1).2 hamps

end Coelestis.ContinuumMechanics
