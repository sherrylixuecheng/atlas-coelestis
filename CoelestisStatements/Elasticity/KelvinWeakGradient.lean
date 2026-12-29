import CoelestisStatements.Elasticity.KelvinDistributionalNavier
import CoelestisStatements.Elasticity.KelvinPuncturedStressBalance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-21 · The weak gradient and Lamé stress of the Kelvin displacement

The existing Kelvin point-force displacement, expressed on Physlib's
three-dimensional Euclidean space, has weak first derivatives represented by
its classical Fréchet gradient. Consequently the actual Euclidean Lamé stress,
pulled back by the Cartesian basis isometry, is the regular representative of
the stress formed from the weak derivatives. Its distributional divergence is
the same −Fδ₀ as in the Navier displacement equation.

The weak first derivatives are obtained by replacing r with √(r²+ε²)
and integrating by parts for the smooth regularizations. Uniform estimates
by r⁻¹ for the displacement and r⁻² for its derivatives justify passing to
the limit against Schwartz tests in dimension three.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped Space

local notation "X₃" => Space 3
local notation "D₃" => Physlib.Distribution ℝ (Space 3) ℝ

/-- The existing displacement component evaluated in the coordinates of Physlib's space. -/
noncomputable def kelvinSpaceDisplacement (μ ν : ℝ) (F : Fin 3 → ℝ)
    (i : Fin 3) (x : X₃) : ℝ :=
  kelvinDisplacement μ ν F x.val i

/-- The classical Fréchet partial in a Cartesian basis direction of Physlib's space. -/
noncomputable def kelvinSpaceDisplacementPartial (μ ν : ℝ) (F : Fin 3 → ℝ)
    (i j : Fin 3) (x : X₃) : ℝ :=
  fderiv ℝ (kelvinSpaceDisplacement μ ν F i) x (Space.basis j)

/-- All weak Cartesian derivatives of the actual Kelvin displacement are represented
by their classical Fréchet derivative functions. -/
theorem kelvin_weak_first_derivative (μ ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) :
    ∃ hU : ∀ i, Space.IsDistBounded (kelvinSpaceDisplacement μ ν F i),
      ∃ hG : ∀ i j, Space.IsDistBounded (kelvinSpaceDisplacementPartial μ ν F i j),
        ∀ i j : Fin 3,
          Space.distDeriv j (Space.distOfFunction _ (hU i)) =
            Space.distOfFunction _ (hG i j) := by
  sorry

/-- The Euclidean Fréchet stress represents the weak Lamé stress after pullback,
and its divergence agrees with the Navier displacement point source. -/
theorem kelvin_weak_stress_identification (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) :
    ∃ hU : ∀ i, Space.IsDistBounded (kelvinSpaceDisplacement μ ν F i),
      ∃ hS : ∀ i j, Space.IsDistBounded
          (fun x : X₃ => kelvinFrechetStress μ lam ν F (Space.basis.repr x) i j),
        (∀ i j : Fin 3,
          Space.distOfFunction _ (hS i j) =
            (lam * delta i j) • (∑ k : Fin 3, Space.distDeriv k (Space.distOfFunction _ (hU k))) +
              μ • (Space.distDeriv j (Space.distOfFunction _ (hU i)) +
                Space.distDeriv i (Space.distOfFunction _ (hU j)))) ∧
        (∀ i : Fin 3, (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hS i j))) =
          (-F i) • diracDelta ℝ (0 : X₃)) := by
  sorry

end Coelestis.Elasticity
