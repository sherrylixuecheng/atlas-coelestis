import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicStability

/-! At spacing π the exact threshold is 8π⁴. Test a neutral classical
trajectory there and strict energy increase above it. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

private theorem threshold_pi : rayleighPeriodicThreshold Real.pi = 8 * Real.pi ^ 4 := by
  have hSqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRatio : (Real.pi / Real.sqrt 2) / Real.pi = 1 / Real.sqrt 2 := by
    field_simp [Real.pi_ne_zero, hSqrt.ne']
  have hFloor : ⌊(Real.pi / Real.sqrt 2) / Real.pi⌋₊ = 0 := by
    rw [hRatio]
    exact Nat.floor_eq_zero.mpr ((div_lt_one hSqrt).mpr
      (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)))
  simp only [rayleighPeriodicThreshold, hFloor, max_eq_left (by decide : (0 : ℕ) ≤ 1),
    Nat.zero_add, Nat.cast_one, one_mul, min_self, rayleighPeriodicFundamental]
  field_simp [Real.pi_ne_zero]
  ring

example : ∃ j : ℕ, 0 < j ∧ ∃ w θ wDot θDot : ℝ → ℝ → ℝ,
    RayleighBenardClassicalEvolution ((j : ℝ) * Real.pi) 1 (8 * Real.pi ^ 4) w θ wDot θDot ∧
      0 < rayleighBenardVerticalEnergy w θ 0 ∧
      ∀ t : ℝ, rayleighBenardVerticalEnergy w θ t = rayleighBenardVerticalEnergy w θ 0 := by
  obtain ⟨j, hj, _, σ, w, θ, wDot, θDot, _, hZero, hEvolution, hInitial, hEnergy⟩ :=
    rayleigh_periodic_classical_nondecay Real.pi 1 (8 * Real.pi ^ 4) Real.pi_pos one_pos
      threshold_pi.le
  have hσ := hZero.mpr threshold_pi.symm
  exact ⟨j, hj, w, θ, wDot, θDot, hEvolution, hInitial, fun t => by
    simpa [hσ] using hEnergy t⟩

example : ∃ j : ℕ, 0 < j ∧ ∃ w θ wDot θDot : ℝ → ℝ → ℝ,
    RayleighBenardClassicalEvolution ((j : ℝ) * Real.pi) 1 (9 * Real.pi ^ 4) w θ wDot θDot ∧
      0 < rayleighBenardVerticalEnergy w θ 0 ∧
      rayleighBenardVerticalEnergy w θ 0 < rayleighBenardVerticalEnergy w θ 1 := by
  have hRa : rayleighPeriodicThreshold Real.pi < 9 * Real.pi ^ 4 := by
    rw [threshold_pi]
    have h : 0 < Real.pi ^ 4 := by positivity
    linarith
  obtain ⟨j, hj, _, σ, w, θ, wDot, θDot, hσ, hZero, hEvolution, hInitial, hEnergy⟩ :=
    rayleigh_periodic_classical_nondecay Real.pi 1 (9 * Real.pi ^ 4) Real.pi_pos one_pos hRa.le
  have hPositive : 0 < σ := lt_of_le_of_ne hσ fun h => hRa.ne ((hZero.mp h.symm).symm)
  refine ⟨j, hj, w, θ, wDot, θDot, hEvolution, hInitial, ?_⟩
  rw [hEnergy 1]
  exact lt_mul_of_one_lt_right hInitial
    (Real.one_lt_exp_iff.mpr (show 0 < 2 * σ * (1 : ℝ) by positivity))

end Coelestis.ContinuumMechanics
