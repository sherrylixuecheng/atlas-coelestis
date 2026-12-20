import Coelestis.Plasma.LorentzianVolterraSolvability

/-! PL-08 tests for the retarded Lorentzian density equation. -/

set_option autoImplicit false

namespace Coelestis.Plasma

-- Existence for a nonzero continuous input with nonzero width and coupling.
example : ∃ ρ : ℝ → ℂ, Continuous ρ ∧
    ∀ t : ℝ, 0 ≤ t → ρ t = 1 +
      ∫ s in (0 : ℝ)..t, -(1 : ℂ)^2 * ((t-s : ℝ) : ℂ) *
        (Real.exp (-(1 : ℝ)*(t-s)) : ℂ) * ρ s := by
  obtain ⟨ρ, hρ, hEq, _⟩ :=
    lorentzian_volterra_solvability (fun _ => 1) 1 1 continuous_const
  exact ⟨ρ, hρ, by simpa using hEq⟩

-- Without coupling the density equals the input, even away from the initial time.
example (g : ℝ → ℂ) (hg : Continuous g) :
    ∃ ρ : ℝ → ℂ, Continuous ρ ∧ ρ 2 = g 2 := by
  obtain ⟨ρ, hρ, hEq, _⟩ := lorentzian_volterra_solvability g 1 0 hg
  refine ⟨ρ, hρ, ?_⟩
  simpa using hEq 2 (by norm_num)

end Coelestis.Plasma
