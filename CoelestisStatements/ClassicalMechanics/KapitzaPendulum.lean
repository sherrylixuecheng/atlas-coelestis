import CoelestisStatements.ClassicalMechanics.LagrangeDirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kapitza pendulum in the leading high-frequency averaged model (CM-28)

A point mass `m` is attached to a massless rigid rod of length `l` in a uniform
gravitational field `g`. The pivot oscillates vertically with amplitude `a` and
angular frequency `ω`. The angle is measured from the upright configuration.
We take the leading high-frequency torque as model input: after the first
micromotion correction, the fast-phase term to average is
`-m a² ω² sin θ cos θ cos² φ`, where `φ` is the phase of the drive. This is the
product of the angle derivative of the drive torque and the leading fast angular
displacement at fixed slow angle. The model presumes drive frequency large
compared with `√(g/l)` and a small fast displacement. No averaging error bound or
stability statement for the exact periodically driven equation is asserted.

The mean of `cos² φ` over the cycle is 1/2, yielding the derivative of the
effective potential. Its difference from the upright value factors into
`(1 - cos θ)` times a continuous factor whose sign at zero gives the strict
minimum threshold. At equality, for positive mass, the gap is a nonpositive
quadratic in `1 - cos θ`, and it can vanish identically in the degenerate case.
The Lagrange–Dirichlet theorem then gives Lyapunov stability for solutions of
the averaged conservative system above threshold.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ClassicalMechanics

/-- The leading averaged potential, with angle measured from upright. -/
noncomputable def kapitzaPotential (m g l a ω θ : ℝ) : ℝ :=
  m * g * l * Real.cos θ + (m * a ^ 2 * ω ^ 2 / 4) * Real.sin θ ^ 2

/-- The effective potential generates the leading slow torque obtained by taking the
fast-phase mean of the micromotion correction and adding the gravitational torque. -/
theorem kapitza_potential_hasDerivAt (m g l a ω θ : ℝ) :
    HasDerivAt (kapitzaPotential m g l a ω)
      (-(m * g * l * Real.sin θ) +
        (m * a ^ 2 * ω ^ 2 * Real.sin θ * Real.cos θ) *
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2) / (2 * Real.pi))) θ := by
  sorry

/-- The upright angle is a strict local minimum of the leading averaged potential
exactly when the squared peak pivot speed exceeds `2 * g * l`. -/
theorem kapitza_upright_strict_min_iff {m g l a ω : ℝ} (hm : 0 < m) :
    (∀ᶠ θ in 𝓝[≠] (0 : ℝ), kapitzaPotential m g l a ω 0 < kapitzaPotential m g l a ω θ) ↔
      2 * g * l < a ^ 2 * ω ^ 2 := by
  sorry

/-- Above threshold, all global solutions of the leading averaged Newton equation
starting close to the upright equilibrium stay close in angle and momentum. The
positive moment of inertia is `m * l ^ 2`. -/
theorem kapitza_upright_stable {m g l a ω : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hDrive : 2 * g * l < a ^ 2 * ω ^ 2) :
    ∀ ε > 0, ∃ δ > 0, ∀ q p : ℝ → EuclideanSpace ℝ (Fin 1),
      IsNewtonSolution (m * l ^ 2) (fun x => kapitzaPotential m g l a ω (x 0)) q p →
      ‖q 0‖ + ‖p 0‖ < δ → ∀ t, 0 ≤ t → ‖q t‖ + ‖p t‖ < ε := by
  sorry

end Coelestis.ClassicalMechanics
