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
  have hexp (U : Matrix ι ι ℂ) (hU : U ^ 2 = 0) : NormedSpace.exp U = 1 + U := by
    rw [NormedSpace.exp_eq_tsum_rat]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      have h : 2 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      rw [show n = 2 + (n - 2) by omega, pow_add, hU, zero_mul, smul_zero]
  unfold transformed
  rw [hexp T hT, hexp (-T) (by simpa only [neg_sq] using hT)]
  noncomm_ring

end Coelestis.Correlation
