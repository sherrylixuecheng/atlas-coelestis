import PhyslibAlpha.CondensedMatter.IsingModel.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports PhyslibAlpha.CondensedMatter.IsingModel.Basic. -/
/-!
# Periodic square-lattice Ising partition function as a transfer trace (CP-40)

The finite, zero-field, isotropic Ising model has width `w + 1`, height `h + 1`,
and coupling `K = β J`. Each site supplies its positive horizontal and vertical
nearest-neighbour bond, with periodic indices. At sizes one or two this convention
retains the resulting self-bonds or parallel bonds. The transfer matrix assigns
the horizontal weight to the source row and the vertical weight to the pair of
successive rows. Factoring the Boltzmann weight into row weights and summing over
intermediate rows identifies the partition function with a trace. This is a step
toward CP-05. The leading-eigenvalue formula and thermodynamic limit require
additional arguments.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

-- `Fin.lastCases 0 Fin.succ` advances periodically, wrapping the last site to zero.
-- Inline it so the proof and challenge elaborate the same successor expression.

/-- The real row transfer matrix, with horizontal bonds charged to the source row. -/
noncomputable def isingTorusTransfer (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b => Real.exp (K * (∑ x,
    (IsingModel.spin (a x) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (a x) * IsingModel.spin (b x))))

/-- The periodic partition function, summed over all spin configurations. -/
noncomputable def isingTorusPartition (w h : ℕ) (K : ℝ) : ℝ :=
  ∑ σ : Fin (h + 1) → Fin (w + 1) → Bool, Real.exp (K * (∑ y, ∑ x,
    (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))))

/-- Periodic closure in the row direction turns the transfer product into a trace. -/
theorem isingTorusPartition_eq_trace (w h : ℕ) (K : ℝ) :
    isingTorusPartition w h K = Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  sorry

end Coelestis.CriticalPhenomena
