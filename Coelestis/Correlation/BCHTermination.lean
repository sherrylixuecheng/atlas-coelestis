import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation

/-!
# CR-09 · Exact termination of the BCH conjugation expansion

For finite square complex matrices, put `ad_T(X) = XT - TX`. If
`ad_T^(k+1)(H) = 0`, the coupled-cluster similarity transform
`exp(-T) H exp(T)` is exactly the sum of the iterated commutators through degree
`k`, with coefficients `1/n!`. The proof identifies the conjugation with the
exponential of the bounded commutator operator and drops the zero terms.
The vanishing criterion is a hypothesis. Its derivation at `k = 4` for a
two-body Hamiltonian and an excitation-only cluster operator is outside this statement.
-/

namespace Coelestis.Correlation

open NormedSpace
open scoped BigOperators Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iteration of the right commutator `X ↦ XT - TX`, starting from `H`. -/
def bchCommutatorIterate {A : Type*} [NonUnitalNonAssocRing A] (H T : A) : ℕ → A
  | 0 => H
  | n + 1 => bchCommutatorIterate H T n * T - T * bchCommutatorIterate H T n

private theorem exp_conjugate_eq_bch_sum {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (H T : A) (k : ℕ) (hVanish : bchCommutatorIterate H T (k + 1) = 0) :
    exp (-T) * H * exp T =
      ∑ n ∈ Finset.range (k + 1), ((Nat.factorial n : ℝ)⁻¹) • bchCommutatorIterate H T n := by
  let D : A →L[ℝ] A :=
    (ContinuousLinearMap.mul ℝ A).flip T -
      ContinuousLinearMap.mul ℝ A T
  let X (t : ℝ) := exp (t • (-T)) * H * exp (-(t • (-T)))
  have hX (t : ℝ) : HasDerivAt X (D (X t) + 0) t := by
    change HasDerivAt X (X t * T - T * X t + 0) t
    apply (hasDerivAt_exp_conjugate (-T) H t).congr_deriv
    change (-T) * X t - X t * (-T) = X t * T - T * X t + 0
    noncomm_ring
  have h := (hasDerivAt_apply_add_iff_exp_add_integral D H X
    (fun _ => 0) 0 continuous_const).mp ⟨by simp [X], hX⟩ 1
  have hExp : exp (-T) * H * exp T = exp D H := by
    simpa only [X, one_smul, neg_neg, sub_zero,
      map_zero, intervalIntegral.integral_zero, add_zero] using h
  have hPow (n : ℕ) : (D ^ n) H = bchCommutatorIterate H T n := by
    induction n with
    | zero => simp [bchCommutatorIterate]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      rfl
  have hZero (n : ℕ) (hn : n ∉ Finset.range (k + 1)) : (D ^ n) H = 0 := by
    have hkn : k + 1 ≤ n := Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))
    rw [← Nat.sub_add_cancel hkn, pow_add, mul_apply_eq_comp, hPow, hVanish, map_zero]
  let evaluate := ContinuousLinearMap.apply ℝ A H
  rw [hExp, congrFun (exp_eq_tsum ℝ) D]
  change evaluate (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • D ^ n) = _
  rw [evaluate.map_tsum (expSeries_summable' (𝕂 := ℝ) D)]
  simp only [map_smul, evaluate, ContinuousLinearMap.apply_apply]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => by rw [hZero n hn, smul_zero])]
  simp only [hPow]

/-- The similarity transform equals the finite BCH conjugation sum when the next
iterated commutator vanishes. -/
theorem bch_termination (H T : Matrix ι ι ℂ) (k : ℕ)
    (hVanish : bchCommutatorIterate H T (k + 1) = 0) :
    FQChem.VariationalMethods.transformed H T =
      ∑ n ∈ Finset.range (k + 1), ((Nat.factorial n : ℝ)⁻¹) • bchCommutatorIterate H T n := by
  exact exp_conjugate_eq_bch_sum H T k hVanish

end Coelestis.Correlation
