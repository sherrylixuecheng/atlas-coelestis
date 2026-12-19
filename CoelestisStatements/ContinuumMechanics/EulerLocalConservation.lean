import ContinuumMechanics.Fluids.Ideal
import Mathlib.Tactic

/-!
# Local conservation laws for incompressible Euler (FL-03)

For differentiable unforced solutions of the constant-density incompressible
Euler equations, the local mass, conservative momentum and kinetic energy
balances follow by the derivative product rule. Kinetic energy is per unit
volume and the energy flux includes pressure work. Global integral balances
require boundary conditions, and compressible flow requires an internal-energy law.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open _root_.ContinuumMechanics.Fluids _root_.ContinuumMechanics.Korn
open scoped BigOperators

/-- Local mass and momentum balances, with the pressure force in gradient form. -/
theorem euler_local_mass_momentum {n : ℕ} {ρ : ℝ}
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {p : ℝ → (Fin n → ℝ) → ℝ}
    (hE : IsIncompressibleEuler ρ v p (fun _ _ => 0)) (t : ℝ) (x : Fin n → ℝ)
    (hv : DifferentiableAt ℝ (v t) x)
    (ht : ∀ i, DifferentiableAt ℝ (fun s => v s x i) t) :
    dt (fun _ _ => ρ) t x + divergence (fun y => ρ • v t y) x = 0 ∧
    ∀ i, dt (fun s y => ρ * v s y i) t x +
        divergence (fun y j => ρ * v t y i * v t y j) x + pd (p t) i x = 0 := by
  sorry

/-- The pointwise kinetic-energy equation with advective and pressure-work flux. -/
theorem euler_local_kinetic_energy {n : ℕ} {ρ : ℝ}
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {p : ℝ → (Fin n → ℝ) → ℝ}
    (hE : IsIncompressibleEuler ρ v p (fun _ _ => 0)) (t : ℝ) (x : Fin n → ℝ)
    (hv : DifferentiableAt ℝ (v t) x) (hp : DifferentiableAt ℝ (p t) x)
    (ht : ∀ i, DifferentiableAt ℝ (fun s => v s x i) t) :
    dt (fun s y => ρ * kinetic (v s) y) t x +
      divergence (fun y j => (ρ * kinetic (v t) y + p t y) * v t y j) x = 0 := by
  sorry

end Coelestis.ContinuumMechanics
