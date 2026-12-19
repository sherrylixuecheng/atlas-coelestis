import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# NP-18 · First-order isobaric multiplet mass equation

For one isobaric analogue multiplet, write `n = 2T` and index its weights by
`i = 0, ..., n`, so the isospin projection is `T_z = i - T`. Neighbouring nonzero
weight states are connected by the isospin raising map with nonzero coefficients.
The unperturbed mass is common to the multiplet. The projected charge-preserving
first-order perturbation acts on each weight line by the mass shift.

A sum of weight-zero tensor components of ranks 0, 1 and 2 is annihilated by
three commutators with the raising map. We use that operator identity as the
rank restriction. Evaluating it along the weight ladder and cancelling the
nonzero ladder coefficients gives zero third mass differences. Consequently
the first-order masses are quadratic in the isospin projection.

The input is the projected first-order operator on a single multiplet.
The theorem does not derive that operator from a nuclear force, handle mixing
between multiplets, or estimate corrections beyond first order.
-/

namespace Coelestis.NuclearPhysics

/-- The triple raising commutator implies the first-order quadratic mass law on
one isospin multiplet. Complex state spaces can also be treated as real vector spaces. -/
theorem isobaric_multiplet_mass_equation
    {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (raise perturbation : Module.End ℝ V) (state : ℕ → V) (ladder mass : ℕ → ℝ)
    (commonMass : ℝ)
    (hState : ∀ i ≤ n, state i ≠ 0)
    (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hShift : ∀ i ≤ n, perturbation (state i) = (mass i - commonMass) • state i)
    (hRank : ⁅raise, ⁅raise, ⁅raise, perturbation⁆⁆⁆ = 0) :
    ∃ a b c : ℝ, ∀ i : ℕ, i ≤ n →
      mass i = a + b * ((i : ℝ) - (n : ℝ) / 2) + c * ((i : ℝ) - (n : ℝ) / 2)^2 := by
  sorry

end Coelestis.NuclearPhysics
