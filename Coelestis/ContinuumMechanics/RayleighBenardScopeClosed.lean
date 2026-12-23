import Coelestis.ContinuumMechanics.RayleighBenardSineModes

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

/-! FL-60 · Scope-closed extraction of the free-free critical fundamental sine mode.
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
        ((rayleighBenardVertical k (rayleighBenardVertical k
            (rayleighBenardSine 1 w)) z =
          Ra * k ^ 2 * rayleighBenardSine 1 θ z) ∧
        (-rayleighBenardVertical k (rayleighBenardSine 1 θ) z =
          rayleighBenardSine 1 w z))) ∧
      (rayleighBenardSine 1 w 0 = 0 ∧
        rayleighBenardSine 1 w 1 = 0 ∧
          deriv (deriv (rayleighBenardSine 1 w)) 0 = 0 ∧
            deriv (deriv (rayleighBenardSine 1 w)) 1 = 0) ∧
      (rayleighBenardSine 1 θ 0 = 0 ∧
        rayleighBenardSine 1 θ 1 = 0 ∧
          deriv (deriv (rayleighBenardSine 1 θ)) 0 = 0 ∧
            deriv (deriv (rayleighBenardSine 1 θ)) 1 = 0) := by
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
  have hk2 : (Real.pi / Real.sqrt 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt hk)
  have hRa' : q ^ 3 / (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4 := by
    simpa [q] using hRa
  have hamps : q ^ 2 * q = (27 * Real.pi ^ 4 / 4) *
      (Real.pi / Real.sqrt 2) ^ 2 ∧ q * 1 = q := by
    refine ⟨?_, by ring⟩
    calc
      q ^ 2 * q = q ^ 3 := by ring
      _ = (q ^ 3 / (Real.pi / Real.sqrt 2) ^ 2) *
          (Real.pi / Real.sqrt 2) ^ 2 := by field_simp [hk2]
      _ = (27 * Real.pi ^ 4 / 4) * (Real.pi / Real.sqrt 2) ^ 2 := by rw [hRa']
  refine ⟨q, 1, hq, ?_, rayleigh_benard_sine_plate_conditions 1 q,
    rayleigh_benard_sine_plate_conditions 1 1⟩
  exact (rayleigh_benard_sine_mode_iff 1 (by norm_num)
    (Real.pi / Real.sqrt 2) (27 * Real.pi ^ 4 / 4) q 1).2 (by
      simpa [q] using hamps)

end Coelestis.ContinuumMechanics
