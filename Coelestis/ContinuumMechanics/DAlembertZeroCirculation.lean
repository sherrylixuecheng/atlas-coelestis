import Coelestis.ContinuumMechanics.KuttaJoukowski

/-!
# Two-dimensional d’Alembert paradox (FL-02)

For a steady planar potential flow with a holomorphic complex velocity on the
closed exterior of a circle, a uniform far-field stream and no inverse-radius
term, Kutta–Joukowski gives zero complex Blasius force. On a circular cylinder
the same specialization gives zero integrated Bernoulli pressure force.
Both conclusions specialize FL-12 at zero circulation.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Complex Filter Asymptotics Bornology

/-- A zero-circulation far field gives zero Blasius force. -/
theorem dalembert_blasius_eq_zero {W : ℂ → ℂ} {ρ U R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U : ℂ)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    blasiusForce ρ W R = 0 := by
  have hTail' :
      (fun z => W z - (U + (0 : ℝ) / (2 * Real.pi * I * z))) =O[cobounded ℂ]
        fun z => (z ^ 2)⁻¹ := by simpa using hTail
  simpa using (kutta_joukowski (ρ := ρ) hR hW hTail')

/-- The no-circulation cylinder has zero integrated Bernoulli pressure force. -/
theorem dalembert_cylinder_pressure_eq_zero {ρ U a pInf : ℝ} (ha : 0 < a) (p : ℂ → ℝ)
    (hBern : ∀ z : ℂ, ‖z‖ = a →
      p z = pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a 0 z‖ ^ 2)) :
    pressureForceOnCircle p a = 0 := by
  simpa using (cylinder_pressure_force ha p hBern)

end Coelestis.ContinuumMechanics
