import CoelestisStatements.ContinuumMechanics.RayleighBenard
import Mathlib

/-!
# Free-free Boussinesq sine modes (FL-20)

After horizontal Fourier separation, the stationary vertical equations are
L²w = Ra k²θ and −Lθ = w, with L = d²/dz² − k². The sine profiles satisfy
both plate conditions on w, its second derivative, and θ. Evaluating
these profiles at their first interior antinode shows that the vertical
equations within the specified sine ansatz are equivalent to the modal
amplitude equations. Completeness of the vertical sine expansion for
the underlying PDE remains separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Vertical Laplacian after horizontal Fourier separation. -/
noncomputable def rayleighBenardVertical (k : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv u) z - k ^ 2 * u z

/-- A sine profile in a layer of unit height. -/
noncomputable def rayleighBenardSine (n : ℕ) (A : ℝ) (z : ℝ) : ℝ :=
  A * Real.sin (((n : ℝ) * Real.pi) * z)

/-- In the sine ansatz, the stationary vertical equations and the amplitude equations are equivalent. -/
theorem rayleigh_benard_sine_mode_iff (n : ℕ) (hn : 0 < n) (k Ra w θ : ℝ) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    (∀ z : ℝ,
      rayleighBenardVertical k (rayleighBenardVertical k (rayleighBenardSine n w)) z =
        Ra * k ^ 2 * rayleighBenardSine n θ z ∧
      -rayleighBenardVertical k (rayleighBenardSine n θ) z = rayleighBenardSine n w z) ↔
      q ^ 2 * w = Ra * k ^ 2 * θ ∧ q * θ = w := by
  sorry

/-- The sine profile and its second derivative vanish at both free plates. -/
theorem rayleigh_benard_sine_plate_conditions (n : ℕ) (A : ℝ) :
    rayleighBenardSine n A 0 = 0 ∧ rayleighBenardSine n A 1 = 0 ∧
    deriv (deriv (rayleighBenardSine n A)) 0 = 0 ∧
    deriv (deriv (rayleighBenardSine n A)) 1 = 0 := by
  sorry

end Coelestis.ContinuumMechanics
