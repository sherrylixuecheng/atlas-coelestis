import Coelestis.ContinuumMechanics.RayleighBenardOnset

/-! FL-20 · Tests for the Rayleigh–Bénard onset assembly: the squared total wavenumber at
k_c = π/√2, a marginal (σ = 0) mode at Ra = 27π⁴/4, and the headline at Pr = 1. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Known answer: at k_c = π/√2 the squared total wavenumber of the fundamental mode is 3π²/2. -/
example : (Real.pi / Real.sqrt 2) ^ 2 + Real.pi ^ 2 = 3 * Real.pi ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Non-vacuity: at Pr = 1, Ra = 27π⁴/4 and k = k_c, the sine profile with σ = 0 satisfies
every hypothesis of `RayleighBenardNondecayingMode` (the characteristic equation holds). -/
example : RayleighBenardNondecayingMode (Real.pi / Real.sqrt 2) 1 (27 * Real.pi ^ 4 / 4)
    ((0 : ℝ) : ℂ) (fun z => (rayleighBenardSine 1 1 z : ℂ))
    (fun z => (rayleighBenardSine 1
      (1 / (0 + ((Real.pi / Real.sqrt 2) ^ 2 + Real.pi ^ 2))) z : ℂ)) := by
  apply rayleigh_benard_growing_sine_mode _ 1 _ 0 le_rfl
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Non-vacuity of the headline: with Pr = 1 the threshold Ra = 27π⁴/4 has a mode. -/
example : ∃ k : ℝ, 0 < k ∧ ∃ (σ : ℂ) (w θ : ℝ → ℂ),
    RayleighBenardNondecayingMode k 1 (27 * Real.pi ^ 4 / 4) σ w θ :=
  (rayleigh_benard_onset 1 _ one_pos).1.2 le_rfl

/-- Below threshold (Ra = 0) no nondecaying mode exists. -/
example : ¬ ∃ k : ℝ, 0 < k ∧ ∃ (σ : ℂ) (w θ : ℝ → ℂ),
    RayleighBenardNondecayingMode k 1 0 σ w θ := by
  intro h
  have := (rayleigh_benard_onset 1 0 one_pos).1.1 h
  have : 0 < 27 * Real.pi ^ 4 / 4 := by positivity
  linarith

end Coelestis.ContinuumMechanics
