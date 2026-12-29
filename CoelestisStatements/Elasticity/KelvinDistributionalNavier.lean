import CoelestisStatements.Elasticity.KelvinOffPoleNavier
import Physlib.SpaceAndTime.Space.Norm.Basic

/-!
# EA-21 · Distributional Navier point source of the Kelvin displacement

The actual Cartesian Kelvin displacement on three-dimensional Euclidean space
defines a tempered distribution. For μ > 0, ν < 1/2 and
(1 − 2ν) λ = 2μν, its Navier operator is −F times the Dirac distribution at
the origin. The coordinates of Physlib's `Space 3` are supplied to the
existing displacement, and all distributional derivatives act on Schwartz tests.

The proof writes the Kelvin tensor using the first and second distributional
derivatives of the radius. Physlib supplies Δr = 2/r and Δ(1/r) = −4πδ₀.
A coordinate product rule identifies the distributional Hessian with its
locally integrable expression. Commuting derivatives and applying the Lamé
relation cancels the mixed term.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped Space

/-- The classical Kelvin displacement represents a distribution whose Navier
operator is the negative point force, componentwise. -/
theorem kelvin_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) :
    ∃ hBound : ∀ i, Space.IsDistBounded (fun x : Space 3 => kelvinDisplacement μ ν F x.val i),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hBound i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hBound j))) =
          (-F i) • diracDelta ℝ (0 : Space 3) := by
  sorry

end Coelestis.Elasticity
