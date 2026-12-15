import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Isolobal fragment replacement in a frontier-orbital model (IC-10)

Hoffmann's analogy compares the number, symmetry, shape, approximate energies
and occupancy of frontier orbitals. This is a conditional one-electron model
with finite real orthonormal orbital bases and a diagonal fragment block.
A bijection pairs the frontier orbitals. Matching symmetry labels and
occupations are assumed independently of the energy comparison. For a fixed
environment, assume exact equality of the paired fragment-to-environment
couplings after choosing compatible orbital phases. This is the model's
coupling assumption on the orbital shapes and symmetry. The environment
block is held fixed. Each paired orbital energy may differ by at most δ.

In the same trial state transported along the pairing, the coupling terms
cancel. The change of the energy expectation is bounded by δ times the
frontier weight. On a normalized state that weight is at most one. This
model does not infer orbital matching from electron counts or predict
molecular stability, geometries or reaction rates.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open scoped BigOperators

/-- The real one-electron expectation before normalization. The environment
matrix is physically symmetric; its unchanged contribution cancels even
without that hypothesis. The two off-diagonal blocks are transposes. -/
def frontierQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (energy : ι → ℝ) (coupling : ι → κ → ℝ) (environment : κ → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  (∑ i, energy i * x i ^ 2) +
    2 * (∑ i, ∑ j, x i * coupling i j * y j) +
    (∑ j, ∑ k, y j * environment j k * y k)

/-- Replacement preserves the number of modeled frontier electrons in each
symmetry class. With the matched couplings, the one-electron quadratic form
changes by at most the maximum frontier energy error times the trial state's
frontier weight. -/
theorem isolobal_replacement {ι ι' κ S : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq S]
    (pair : ι ≃ ι') (energy : ι → ℝ) (energy' : ι' → ℝ)
    (symmetry : ι → S) (symmetry' : ι' → S) (occupation : ι → Fin 3)
    (occupation' : ι' → Fin 3) (coupling : ι → κ → ℝ) (coupling' : ι' → κ → ℝ)
    (environment : κ → κ → ℝ) (δ : ℝ)
    (hSymmetry : ∀ i, symmetry i = symmetry' (pair i))
    (hOccupation : ∀ i, occupation i = occupation' (pair i))
    (hCoupling : ∀ i j, coupling i j = coupling' (pair i) j)
    (hEnergy : ∀ i, |energy i - energy' (pair i)| ≤ δ)
    (x : ι → ℝ) (y : κ → ℝ) :
    (∀ s : S, (∑ i, if symmetry i = s then (occupation i).val else 0) =
      (∑ i, if symmetry' i = s then (occupation' i).val else 0)) ∧
    |frontierQuadratic energy coupling environment x y -
      frontierQuadratic energy' coupling' environment (x ∘ pair.symm) y| ≤
      δ * ∑ i, x i ^ 2 := by
  sorry

end Coelestis.Inorganic
