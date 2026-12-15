import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Action-angle coordinates for separable radial Hamiltonians (CM-10)

On a product of finitely many punctured canonical planes with coordinates (q, p),
the action in each plane is (q² + p²) / 2 > 0. The angle is taken modulo 2π
with q = √(2I) cos θ and p = -√(2I) sin θ. Complex polar coordinates give
the inverse, and differentiation of the real angle lift proves preservation of
the canonical symplectic pairing. If each Hamiltonian summand is a differentiable
function of its own action, angular translation at its derivative gives a
Hamiltonian trajectory on every joint action torus.

This is an explicit radial model of the Liouville–Arnold normal form. The general
existence theorem near an arbitrary compact connected regular common fibre is open here.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

noncomputable section

open scoped BigOperators

/-- Canonical action in a plane with position and momentum coordinates (q, p). -/
def radialAction (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / 2

/-- Inverse action-angle map in one mode, with a genuine circle-valued angle. -/
def radialToPhase (action : ℝ) (angle : Real.Angle) : ℝ × ℝ :=
  (√(2 * action) * angle.cos, -(√(2 * action) * angle.sin))

/-- A positive joint action level has a unique angle vector for each point in the level. -/
theorem radial_jointLevel_unique_angles {n : ℕ} (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i) (x : Fin n → ℝ × ℝ) :
    (∀ i, radialAction (x i) = action i) ↔
      ∃! angle : Fin n → Real.Angle, ∀ i, radialToPhase (action i) (angle i) = x i := by
  sorry

/-- The explicit angle parametrization gives a homeomorphism with the joint action torus. -/
theorem radial_jointLevel_homeomorphic {n : ℕ} (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i) :
    Nonempty ((Fin n → Real.Angle) ≃ₜ {x : Fin n → ℝ × ℝ // ∀ i, radialAction (x i) = action i}) := by
  sorry

/-- The real lift pulls back the sum of the canonical pairings dq ∧ dp to dθ ∧ dI. -/
theorem radial_actionAngle_preserves_form {n : ℕ}
    (action angle a b c d : Fin n → ℝ) (hAction : ∀ i, 0 < action i) :
    let u := fun i => deriv (fun t : ℝ =>
      radialToPhase (action i + t * a i) (↑(angle i + t * b i))) 0
    let v := fun i => deriv (fun t : ℝ =>
      radialToPhase (action i + t * c i) (↑(angle i + t * d i))) 0
    ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1) =
      ∑ i, (b i * c i - a i * d i) := by
  sorry

/-- Linear angle translation solves Hamilton's equations mode by mode on a fixed action torus.
The single-mode Hamiltonians are K i ∘ radialAction and may be nonlinear in their actions. -/
theorem radial_actionAngle_hamiltonian_flow {n : ℕ}
    (action initial frequency : Fin n → ℝ) (K : Fin n → ℝ → ℝ)
    (hAction : ∀ i, 0 < action i) (hK : ∀ i, HasDerivAt (K i) (frequency i) (action i)) :
    let angle := fun (t : ℝ) i => (↑(initial i) : Real.Angle) + ↑(t * frequency i)
    let x := fun t i => radialToPhase (action i) (angle t i)
    ∀ t i, radialAction (x t i) = action i ∧
      HasDerivAt (fun s => x s i)
        (deriv (fun p => K i (radialAction ((x t i).1, p))) (x t i).2,
          -deriv (fun q => K i (radialAction (q, (x t i).2))) (x t i).1) t := by
  sorry

end

end Coelestis.ClassicalMechanics
