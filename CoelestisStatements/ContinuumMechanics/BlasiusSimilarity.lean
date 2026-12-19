import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# FL-23 · Blasius similarity reduction

For a steady incompressible flat-plate boundary layer with no imposed pressure
gradient, use the similarity variable `η = y / δ(x)` and the usual velocity
ansatz from stream function `U δ(x) f(η)`. The scale has
`δ² = ν x / U` and `δ' = δ / (2 x)` at the point under consideration.
The first three derivatives of the profile justify the chain rule. Continuity
holds identically, and the streamwise momentum equation is equivalent to the
coefficient-one-half Blasius equation. The boundary conditions and existence
of a similarity profile are separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Streamwise velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityU (U : ℝ) (δ f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  U * f' (y / δ x)

/-- Transverse velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityV (U : ℝ) (δ f f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let η := y / δ x
  U * (δ x / (2 * x)) * (η * f' η - f η)

/-- The similarity velocities solve continuity. The zero-pressure-gradient momentum
equation is equivalent pointwise to the Blasius profile equation. -/
theorem blasius_similarity_reduction (U ν x y : ℝ) (δ f f' f'' f''' : ℝ → ℝ)
    (hU : 0 < U) (_hν : 0 < ν) (hx : 0 < x) (hδ : 0 < δ x)
    (hscale : δ x ^ 2 = ν * x / U)
    (hscale' : HasDerivAt δ (δ x / (2 * x)) x)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (f'' η) η)
    (hf'' : ∀ η, HasDerivAt f'' (f''' η) η) :
    let η := y / δ x
    let u := blasiusSimilarityU U δ f'
    let v := blasiusSimilarityV U δ f f'
    deriv (fun a => u a y) x + deriv (v x) y = 0 ∧
      (u x y * deriv (fun a => u a y) x + v x y * deriv (u x) y =
        ν * deriv (deriv (u x)) y ↔ f''' η + f η * f'' η / 2 = 0) := by
  sorry

end Coelestis.ContinuumMechanics
