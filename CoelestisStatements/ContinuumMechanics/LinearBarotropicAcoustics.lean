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


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Three-dimensional form (FL-24.3)

Positions are `x : Fin 3 → ℝ`, the velocity perturbation is `v t x i`, and the partial
derivative along axis `i` at `x` is the derivative of `a ↦ F (Function.update x i a)`
at `x i`. The linearized equations are `r_t + ρ₀ ∑ᵢ ∂ᵢ vᵢ = 0` and
`ρ₀ ∂_t vᵢ + P'(ρ₀) ∂ᵢ r = 0`. Differentiating continuity in time and each momentum
component along its own axis, and exchanging the mixed partials of each `vᵢ`,
gives `r_tt = P'(ρ₀) Δ r`. Written by Claude Opus 5.5 medium.
-/

/-- A density perturbation of the linearized barotropic equations in three dimensions
obeys the wave equation `∂ₜ² r = P'(ρ₀) Δ r`. -/
theorem linear_barotropic_acoustic_wave_3d (P : ℝ → ℝ) (ρ₀ : ℝ)
    (r : ℝ → (Fin 3 → ℝ) → ℝ) (v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (_hρ : 0 < ρ₀)
    (hcont : ∀ t x, deriv (fun s => r s x) t +
      ρ₀ * ∑ i, deriv (fun a => v t (Function.update x i a) i) (x i) = 0)
    (hmom : ∀ t x i, ρ₀ * deriv (fun s => v s x i) t +
      deriv P ρ₀ * deriv (fun a => r t (Function.update x i a)) (x i) = 0)
    (hvtx : ∀ t x i, DifferentiableAt ℝ
      (fun a => deriv (fun s => v s (Function.update x i a) i) t) (x i))
    (hvxt : ∀ t x i, DifferentiableAt ℝ
      (fun s => deriv (fun a => v s (Function.update x i a) i) (x i)) t)
    (hmixed : ∀ t x i,
      deriv (fun s => deriv (fun a => v s (Function.update x i a) i) (x i)) t =
        deriv (fun a => deriv (fun s => v s (Function.update x i a) i) t) (x i))
    (t : ℝ) (x : Fin 3 → ℝ) :
    deriv (fun s => deriv (fun a => r a x) s) t =
      deriv P ρ₀ * ∑ i, deriv (fun a => deriv (fun b => r t (Function.update x i b)) a)
        (x i) := by
  sorry

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Partial derivative of `f : ℝⁿ → ℝ` along coordinate `i` at `x`. -/
noncomputable def coordPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun a => f (Function.update x i a)) (x i)

/-- Linear barotropic acoustics in `n` space dimensions (n = 3 for sound in a gas):
about a uniform resting state of density `ρ₀`, the linearized continuity equation
`∂ₜr + ρ₀ ∇·v = 0` and momentum equations `ρ₀ ∂ₜvᵢ + P'(ρ₀) ∂ᵢr = 0` give the wave
equation `∂ₜ²r = P'(ρ₀) Δr`. The time derivative of each `∂ᵢvᵢ` is assumed to exist
and to commute with `∂ᵢ`. -/
theorem linear_barotropic_acoustic_wave_nd {n : ℕ} (P : ℝ → ℝ) (ρ₀ : ℝ)
    (r : ℝ → (Fin n → ℝ) → ℝ) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (_hρ : 0 < ρ₀)
    (hcont : ∀ t x, deriv (fun s => r s x) t +
      ρ₀ * ∑ i, coordPartial (fun y => v t y i) i x = 0)
    (hmom : ∀ t x i, ρ₀ * deriv (fun s => v s x i) t + deriv P ρ₀ * coordPartial (r t) i x = 0)
    (hvxt : ∀ t x i, DifferentiableAt ℝ (fun s => coordPartial (fun y => v s y i) i x) t)
    (hmixed : ∀ t x i, deriv (fun s => coordPartial (fun y => v s y i) i x) t =
      coordPartial (fun y => deriv (fun s => v s y i) t) i x)
    (t : ℝ) (x : Fin n → ℝ) :
    deriv (fun s => deriv (fun a => r a x) s) t =
      deriv P ρ₀ * ∑ i, coordPartial (coordPartial (r t) i) i x := by
  sorry

end Coelestis.ContinuumMechanics
