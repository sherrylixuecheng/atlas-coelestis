import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.Tactic.NoncommRing

/-!
# CR-16 · Coupled-cluster transform for a square-zero excitation

An excitation that cannot act twice has T²=0. Its exponential terminates
after the linear term, and the exact transformed Hamiltonian terminates
after the quadratic contribution −THT. The result covers one square-zero
cluster operator, not generic multiexcitation operators.
-/
namespace Coelestis.Correlation

open FQChem.VariationalMethods

/-- For a square-zero cluster operator the similarity transform is an exact
quadratic expression. -/
theorem cc_single_excitation_transform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H T : Matrix ι ι ℂ) (hT : T ^ 2 = 0) :
    transformed H T = H + H * T - T * H - T * H * T := by
  sorry

end Coelestis.Correlation
