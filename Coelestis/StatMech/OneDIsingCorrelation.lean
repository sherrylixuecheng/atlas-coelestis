import ComparatorChallenges.OneDIsingCorrelation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SM-38 (SM-09 statement) · Exact two-point correlation of an open Ising chain

The imported model has finite length, a constant nearest-neighbour coupling,
free boundaries and zero external field. Summing out the leftmost spin gives
a constant factor in the partition function and in any observable of the
remaining spins. With an insertion of the leftmost spin, summation gives
that factor times the next spin and the hyperbolic tangent of the coupling
times inverse temperature. Iterating these identities gives the exact
correlation for arbitrary ordered site pairs. The result is finite-volume.

The same summation over the leftmost spin gives the exact partition function
`Z_N = 2 (2 cosh βJ)^N` of the chain with `N` bonds, hence the exact zero-field
free energy per bond, `(log Z_N) / N → log (2 cosh βJ)` (SM-38.2, SM-38.3).
Fields and periodic boundary conditions are not covered.
-/

namespace Coelestis.StatMech

open ComparatorChallenges.OneDIsingCorrelation
open Filter
open scoped BigOperators Topology

private theorem weight_cons {N : ℕ} (J β : ℝ) (b : Bool) (σ : Fin (N + 1) → Bool) :
    weight (N := N + 1) J β (Fin.cons b σ) =
      Real.exp (β * J * spin b * spin (σ 0)) * weight J β σ := by
  unfold weight energy
  rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
  simp [mul_assoc]

private theorem sum_spin_cons {N : ℕ} (f : (Fin (N + 2) → Bool) → ℝ) :
    ∑ σ, f σ = ∑ τ : Fin (N + 1) → Bool, (f (Fin.cons false τ) + f (Fin.cons true τ)) := by
  calc
    ∑ σ, f σ = ∑ p : (Fin (N + 1) → Bool) × Bool, f (Fin.cons p.2 p.1) :=
      (Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Bool))
        _ _ (fun p => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp [add_comm]

private theorem sum_weight_tail {N : ℕ} (J β : ℝ) (f : (Fin (N + 1) → Bool) → ℝ) :
    ∑ σ : Fin (N + 2) → Bool, weight J β σ * f (fun i => σ i.succ) =
      (Real.exp (β * J) + Real.exp (-(β * J))) * ∑ σ, weight J β σ * f σ := by
  rw [sum_spin_cons, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Fin.cons_succ, weight_cons]
  cases σ 0 <;> simp [spin, add_mul, mul_assoc, add_comm]

private theorem sum_weight_head {N : ℕ} (J β : ℝ) (f : (Fin (N + 1) → Bool) → ℝ) :
    ∑ σ : Fin (N + 2) → Bool, weight J β σ * spin (σ 0) * f (fun i => σ i.succ) =
      (Real.exp (β * J) - Real.exp (-(β * J))) *
        ∑ σ, weight J β σ * spin (σ 0) * f σ := by
  rw [sum_spin_cons, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Fin.cons_succ, Fin.cons_zero, weight_cons]
  cases σ 0 <;> simp [spin] <;> ring

private theorem corr_diagonal {N : ℕ} (J β : ℝ) (i : Fin (N + 1)) : corr J β i i = 1 := by
  have hPos : 0 < ∑ σ : Fin (N + 1) → Bool, weight J β σ :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold corr
  convert div_self hPos.ne' using 2
  apply Finset.sum_congr rfl
  intro σ _
  cases σ i <;> simp [spin]

private theorem corr_succ_succ {N : ℕ} (J β : ℝ) (i j : Fin (N + 1)) :
    corr J β i.succ j.succ = corr J β i j := by
  unfold corr
  simp_rw [mul_assoc (weight J β _)]
  have hNum := sum_weight_tail J β (fun σ : Fin (N + 1) → Bool => spin (σ i) * spin (σ j))
  have hDen := sum_weight_tail J β (fun _ : Fin (N + 1) → Bool => 1)
  simp only [mul_one] at hDen
  rw [hNum, hDen, mul_div_mul_left]
  exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

private theorem corr_zero_succ {N : ℕ} (J β : ℝ) (j : Fin (N + 1)) :
    corr J β 0 j.succ = Real.tanh (β * J) * corr J β 0 j := by
  unfold corr
  have hNum := sum_weight_head J β (fun σ : Fin (N + 1) → Bool => spin (σ j))
  have hDen := sum_weight_tail J β (fun _ : Fin (N + 1) → Bool => 1)
  simp only [mul_one] at hDen
  rw [hNum, hDen, Real.tanh_eq, mul_div_mul_comm]

/-- The upstream correlation formula holds for all chain lengths, including one site. -/
private theorem ising_open_chain_correlation {N : ℕ} (J β : ℝ) (i j : Fin (N + 1)) (hij : i ≤ j) :
    corr J β i j = Real.tanh (β * J) ^ (j.val - i.val) := by
  induction N with
  | zero =>
    have heq : j = i := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp [heq, corr_diagonal]
  | succ N ih =>
    refine Fin.cases ?_ (fun i => ?_) i hij
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        simp [corr_diagonal]
      · intro _
        rw [corr_zero_succ, ih 0 j (Fin.zero_le _)]
        simp [pow_succ']
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact (not_le_of_gt (Fin.succ_pos _) h).elim
      · intro h
        rw [corr_succ_succ, ih i j (Fin.succ_le_succ_iff.mp h)]
        simp

/-- This proves the imported proposition with its original model assumptions. -/
theorem ising_open_chain_correlation_decay : CorrelationDecay := by
  intro N J β model i j hij
  exact ising_open_chain_correlation J β i j hij

/-- Exact zero-field partition function of the open chain with `N` bonds (SM-38.2). -/
theorem ising_open_chain_partition (N : ℕ) (J β : ℝ) :
    ∑ σ : Fin (N + 1) → Bool, weight J β σ = 2 * (2 * Real.cosh (β * J)) ^ N := by
  induction N with
  | zero => simp [weight, energy]
  | succ N ih =>
    have h := sum_weight_tail J β (fun _ : Fin (N + 1) → Bool => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, ih, Real.cosh_eq]
    ring

/-- Exact zero-field free energy per bond: `(log Z_N) / N → log (2 cosh βJ)` (SM-38.3). -/
theorem ising_open_chain_free_energy (J β : ℝ) :
    Tendsto (fun N : ℕ => Real.log (∑ σ : Fin (N + 1) → Bool, weight J β σ) / N) atTop
      (𝓝 (Real.log (2 * Real.cosh (β * J)))) := by
  have hc : 0 < 2 * Real.cosh (β * J) := by
    have := Real.cosh_pos (β * J)
    linarith
  have hlim : Tendsto (fun N : ℕ => Real.log 2 / (N : ℝ) + Real.log (2 * Real.cosh (β * J)))
      atTop (𝓝 (0 + Real.log (2 * Real.cosh (β * J)))) :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [ising_open_chain_partition, Real.log_mul two_ne_zero (pow_pos hc N).ne', Real.log_pow]
  field_simp

end Coelestis.StatMech
