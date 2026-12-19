import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# FL-24 · Linear longitudinal acoustics

About a spatially uniform resting state of density `ρ₀ > 0`, the
one-dimensional linearized continuity and momentum equations are
`r_t + ρ₀ v_x = 0` and `ρ₀ v_t + P'(ρ₀) r_x = 0`.
The coefficient is the first variation of the barotropic pressure law. We
differentiate continuity in time and momentum in space, commute the mixed
partials of velocity, and eliminate velocity. The nonlinear error analysis and
multidimensional propagation are separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- First variation of barotropic pressure along a density perturbation of amplitude `r`. -/
theorem barotropic_pressure_first_variation (P : ℝ → ℝ) (ρ₀ r : ℝ)
    (hP : DifferentiableAt ℝ P ρ₀) :
    HasDerivAt (fun ε : ℝ => P (ρ₀ + ε * r)) (deriv P ρ₀ * r) 0 := by
  sorry

/-- A longitudinal density perturbation obeys the linear wave equation with
squared speed given by the pressure derivative at the uniform state. -/
theorem linear_barotropic_acoustic_wave (P : ℝ → ℝ) (ρ₀ : ℝ)
    (r v : ℝ → ℝ → ℝ) (_hρ : 0 < ρ₀)
    (hcont : ∀ t x, deriv (fun s => r s x) t + ρ₀ * deriv (v t) x = 0)
    (hmom : ∀ t x, ρ₀ * deriv (fun s => v s x) t + deriv P ρ₀ * deriv (r t) x = 0)
    (hvtx : ∀ t x, DifferentiableAt ℝ (fun a => deriv (fun s => v s a) t) x)
    (hvxt : ∀ t x, DifferentiableAt ℝ (fun s => deriv (v s) x) t)
    (hmixed : ∀ t x, deriv (fun s => deriv (v s) x) t =
      deriv (fun a => deriv (fun s => v s a) t) x)
    (t x : ℝ) :
    deriv (fun s => deriv (fun a => r a x) s) t = deriv P ρ₀ * deriv (deriv (r t)) x := by
  sorry

end Coelestis.ContinuumMechanics
