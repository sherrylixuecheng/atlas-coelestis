import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicThreshold

/-! A coarse horizontal period forces the first wavenumber above the
continuous optimum, and raises the threshold to exactly 8π⁴. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

private theorem periodic_unit_threshold : rayleighPeriodicThreshold Real.pi = 8 * Real.pi ^ 4 := by
  have hSqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRatio : (Real.pi / Real.sqrt 2) / Real.pi = 1 / Real.sqrt 2 := by
    field_simp [Real.pi_ne_zero, hSqrt.ne']
  have hFloor : ⌊(Real.pi / Real.sqrt 2) / Real.pi⌋₊ = 0 := by
    rw [hRatio]
    exact Nat.floor_eq_zero.mpr ((div_lt_one hSqrt).mpr
      (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)))
  simp only [rayleighPeriodicThreshold, hFloor, max_eq_left (by decide : (0 : ℕ) ≤ 1),
    Nat.zero_add, Nat.cast_one, one_mul, min_self, rayleighPeriodicFundamental]
  field_simp [Real.pi_ne_zero] <;> ring

-- A positive Prandtl number and the exact raised threshold admit a
-- nondecaying free-free profile, even though k_c is not in the lattice.
example :
    ∃ j : ℕ, 0 < j ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
      RayleighBenardNondecayingMode ((j : ℝ) * Real.pi) 1 (8 * Real.pi ^ 4) (σ : ℂ) w θ := by
  obtain ⟨j, hj, _, σ, hσ, w, θ, hMode⟩ :=
    rayleigh_periodic_nondamped_sine_profile Real.pi 1 (8 * Real.pi ^ 4)
      Real.pi_pos (by norm_num) periodic_unit_threshold.le
  exact ⟨j, hj, σ, hσ, w, θ, hMode⟩

end Coelestis.ContinuumMechanics
