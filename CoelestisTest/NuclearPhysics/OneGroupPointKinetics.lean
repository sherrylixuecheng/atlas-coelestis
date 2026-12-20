import Coelestis.NuclearPhysics.OneGroupPointKinetics

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-! Known answers: at zero reactivity with `Λ = β = lam = 1` the inhour polynomial is
`ω² + 2ω`, with roots `0` (the critical, constant mode) and `-2`. -/

example : inhourPoly 1 1 1 0 0 = 0 := by
  norm_num [inhourPoly]

example : inhourPoly 1 1 1 0 (-2) = 0 := by
  norm_num [inhourPoly]

example : inhourPoly 1 1 1 0 1 = 3 := by
  norm_num [inhourPoly]

/-! Non-vacuity: the hypotheses of both theorems hold together. -/

example : ∃ ω₁ ω₂ : ℝ, ω₁ < ω₂ ∧ inhourPoly 1 1 1 (1 / 2) ω₁ = 0 ∧
    inhourPoly 1 1 1 (1 / 2) ω₂ = 0 ∧ ∀ ω, inhourPoly 1 1 1 (1 / 2) ω = 0 → ω = ω₁ ∨ ω = ω₂ :=
  inhour_two_roots (1 / 2) one_pos one_pos one_pos

-- The critical steady state `n = C = 1` (with `β / (Λ lam) = 1`) is a solution, and the theorem
-- decomposes it into the two modes; at `t = 0` the power amplitudes add up to `1`.
example : ∃ A₁ A₂ : ℝ, A₁ + A₂ = 1 := by
  obtain ⟨A₁, A₂, h⟩ := one_group_general_solution (Λ := 1) (β := 1) (lam := 1) (ρ := 0)
    (ω₁ := 0) (ω₂ := -2) one_pos one_pos one_pos (by norm_num [inhourPoly])
    (by norm_num [inhourPoly]) (by norm_num) (fun _ => 1) (fun _ => 1)
    (fun t => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num))
    (fun t => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num))
  refine ⟨A₁, A₂, ?_⟩
  have h0 := (h 0).1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  linarith

end Coelestis.NuclearPhysics
