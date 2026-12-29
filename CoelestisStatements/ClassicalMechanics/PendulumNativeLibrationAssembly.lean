import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
import CoelestisStatements.ClassicalMechanics.PendulumLibrationPeriod

/-!
# The native simple pendulum released from rest (CM-17)

For a Physlib simple gravity pendulum with positive mass, length and gravitational acceleration,
the unique smooth angular lift released from rest at `0 < |θ₀| < π` is global. Its least positive
period in the native time coordinate is the classical `periodFormula θ₀`. The scalar libration
orbit is shifted to its turning point, reflected for negative displacement, and lifted to the
one-dimensional angular space. Native ODE uniqueness identifies the solution from its initial
state. At zero displacement the unique solution is the stationary equilibrium, with no least
positive period. The separatrix and rotating motions lie outside this statement.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open scoped Time

/-- The unique native nonlinear motion released from rest below the inverted position has
least positive period `4 √(ℓ/g) K(sin² (θ₀/2))` for either sign of the nonzero displacement. -/
theorem pendulum_native_libration_exact_period
    (S : _root_.ClassicalMechanics.SimplePendulum) {θ₀ : ℝ}
    (hNonzero : θ₀ ≠ 0) (hAmplitude : |θ₀| < Real.pi) :
    ∃ θ : Time → EuclideanSpace ℝ (Fin 1),
      S.IsSolution θ ∧ θ 0 0 = θ₀ ∧ ∂ₜ θ 0 = 0 ∧
      IsLeast {P : ℝ | 0 < P ∧ ∀ t : Time, θ (t + Time.toRealCLE.symm P) = θ t}
        (S.periodFormula θ₀) ∧
      ∀ η : Time → EuclideanSpace ℝ (Fin 1),
        S.IsSolution η → η 0 0 = θ₀ → ∂ₜ η 0 = 0 → η = θ := by
  sorry

/-- Zero displacement at rest gives the stationary angular lift. Its positive periods have
no least element, although the elliptic formula has the usual small-amplitude limit at zero. -/
theorem pendulum_native_rest_equilibrium
    (S : _root_.ClassicalMechanics.SimplePendulum) :
    S.IsSolution (fun _ : Time => (0 : EuclideanSpace ℝ (Fin 1))) ∧
      (∀ θ : Time → EuclideanSpace ℝ (Fin 1),
        S.IsSolution θ → θ 0 0 = 0 → ∂ₜ θ 0 = 0 →
          θ = (fun _ => 0) ∧
            ¬ ∃ P : ℝ, IsLeast
              {T : ℝ | 0 < T ∧ ∀ t : Time, θ (t + Time.toRealCLE.symm T) = θ t} P) := by
  sorry

end Coelestis.ClassicalMechanics
