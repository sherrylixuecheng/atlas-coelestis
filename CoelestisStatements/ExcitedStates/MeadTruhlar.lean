import QM.Finite.ConicalIntersection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# ES-11 · Mead–Truhlar potential on the two-level conical-intersection loop

The electronic Hamiltonian is the real symmetric two-level model from ES-06 restricted to
the nuclear circle, with electronic space complexified. In the upper electronic channel,
the real half-angle eigenvector can be multiplied by `exp(iθ/2)` to obtain a periodic complex
eigenvector. We use the equivalent full-angle expression to compute the connection
`A = i⟨χ, χ'⟩ = -1/2`. For the kinetic operator `-∂²` in the angle and a C² nuclear amplitude,
projection onto this state gives `-(∂ - iA)² + 1/4`. The constant is the diagonal scalar
correction for this model. The positive angular kinetic prefactor has been set to one.

The result concerns a fixed circular path and a single retained channel. Radial motion,
general conical intersections, nuclear permutation symmetry and operator domains are outside
the formalization.
-/

namespace Coelestis.ExcitedStates

open Matrix Complex
open scoped Matrix
open Filter Topology

/-- The single-valued complex upper state, equal to
`exp(iθ/2) (cos(θ/2), sin(θ/2))`. -/
noncomputable def meadTruhlarState (θ : ℝ) : Fin 2 → ℂ :=
  let z := exp ((θ : ℂ) * I)
  ![(1 + z) / 2, I * (1 - z) / 2]

/-- Electronic inner product in the two-component orthonormal coordinate basis. -/
def meadTruhlarInner (u v : Fin 2 → ℂ) : ℂ :=
  (fun j => starRingEnd ℂ (u j)) ⬝ᵥ v

/-- Angular component of the geometric vector potential, in units with ħ = 1. -/
noncomputable def meadTruhlarConnection (θ : ℝ) : ℂ :=
  I * meadTruhlarInner (meadTruhlarState θ)
    (fun j => deriv (fun s => meadTruhlarState s j) θ)

/-- Covariant angular derivative in the chosen complex gauge. -/
noncomputable def meadTruhlarAngularDerivative (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv f θ + I / 2 * f θ

/-- The complex electronic state is periodic, normalized, and belongs to the upper
eigenvalue `+1` of the same real two-level Hamiltonian as ES-06. -/
theorem meadTruhlarState_spec :
    Function.Periodic meadTruhlarState (2 * Real.pi) ∧ ∀ θ : ℝ,
    meadTruhlarInner (meadTruhlarState θ) (meadTruhlarState θ) = 1 ∧
      (QM.Finite.twoLevel 0 (Real.cos θ) (Real.sin θ)).map ((↑) : ℝ → ℂ) *ᵥ
        meadTruhlarState θ = meadTruhlarState θ := by
  sorry

/-- The periodic complex gauge carries the real angular potential `A = -1/2`. -/
theorem meadTruhlarConnection_eq (θ : ℝ) : meadTruhlarConnection θ = -(1 / 2 : ℂ) := by
  sorry

/-- Exact projected angular kinetic energy for the retained upper electronic channel. -/
theorem meadTruhlar_projectedAngularKinetic (f : ℝ → ℂ) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f θ) :
    -meadTruhlarInner (meadTruhlarState θ)
      (fun j => deriv (deriv (fun s => f s * meadTruhlarState s j)) θ) =
        -meadTruhlarAngularDerivative (meadTruhlarAngularDerivative f) θ + f θ / 4 := by
  sorry

end Coelestis.ExcitedStates
