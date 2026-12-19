import Mathlib

/-!
# CM-25 · The Moser pullback identity along a coordinate flow

Along one trajectory of a smooth flow, write J for its spatial Jacobian
and Ω for the matrix of a time-dependent two-form at the moving point.
The Jacobian equation is J' = A J for velocity gradient A. The geometric
Moser equation in coordinates is Ω' + AᵀΩ + ΩA = 0, where the derivative
of Ω follows the trajectory. The actual pulled-back matrix JᵀΩJ is
then constant. The construction of the velocity from a primitive of
the form variation, the local flow and the manifold chart are separate.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open scoped Matrix Matrix.Norms.Operator
/-- Product differentiation preserves the pulled-back form under Moser transport. -/
theorem moser_pullback_transport {n : ℕ}
    (J Ω A Ωdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ t, HasDerivAt J (A t * J t) t)
    (hJT : ∀ t, HasDerivAt (fun s => (J s)ᵀ) ((J t)ᵀ * (A t)ᵀ) t)
    (hΩ : ∀ t, HasDerivAt Ω (Ωdot t) t)
    (hMoser : ∀ t, Ωdot t + (A t)ᵀ * Ω t + Ω t * A t = 0)
    (t : ℝ) :
    (J t)ᵀ * Ω t * J t = (J 0)ᵀ * Ω 0 * J 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r => (J r)ᵀ * Ω r * J r) 0 s := by
    refine (((hJT s).mul (hΩ s)).mul (hJ s)).congr_deriv ?_
    calc
      _ = (J s)ᵀ * (Ωdot s + (A s)ᵀ * Ω s + Ω s * A s) * J s := by
        simp only [Pi.mul_apply]
        noncomm_ring
      _ = 0 := by rw [hMoser]; simp
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

end Coelestis.ClassicalMechanics
