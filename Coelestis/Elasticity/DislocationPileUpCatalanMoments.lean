import Coelestis.Elasticity.DislocationPileUpLaguerre
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# EA-13 · Catalan limits of the normalized finite pile-up moments

Use the actual discrete straight-slip-line equilibrium with positive
interaction A and applied stress τ. For n+1 mobile sites the dimensionless
position is 2τ(xᵢ−x₀)/(A(n+1)). Its empirical order-k moment averages the
k-th power across the mobile sites. Moment zero is one. After
symmetrizing the reciprocal force law and subtracting the diagonal
terms of the divided power, there is an exact convolution recurrence
with a correction proportional to 1/(n+1). For every fixed order the
moments converge to the corresponding Catalan number as the count grows.

The theorem concerns the actual finite equilibria, whose existence and
uniqueness are established separately. Identification of weak convergence
to the continuum density is outside this statement.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The scaled mobile coordinate divided by the positive number of mobile sites. -/
noncomputable def pileUpNormalizedPosition {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  pileUpScaledPosition x A τ i / ((n : ℝ) + 1)

/-- The normalized empirical moment of the finite mobile positions. -/
noncomputable def pileUpEmpiricalMoment {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ : ℝ) (k : ℕ) : ℝ :=
  (∑ i : Fin (n + 1), (pileUpNormalizedPosition x A τ i) ^ k) / ((n : ℝ) + 1)

private lemma normalized_balance {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0) (i : Fin (n + 1)) :
    ((n : ℝ) + 1) / 2 = 1 / pileUpNormalizedPosition x A τ i +
      ∑ j, 1 / (pileUpNormalizedPosition x A τ i - pileUpNormalizedPosition x A τ j) := by
  let N := (n : ℝ) + 1
  let c := 2 * τ / (A * N)
  have hN : 0 < N := by positivity
  have hz (j : Fin (n + 1)) :
      pileUpNormalizedPosition x A τ j = c * (x j.succ - x 0) := by
    unfold pileUpNormalizedPosition pileUpScaledPosition c N
    field_simp [hA.ne', hN.ne']
  have hdiff (j : Fin (n + 1)) : pileUpNormalizedPosition x A τ i -
      pileUpNormalizedPosition x A τ j = c * (x i.succ - x j.succ) := by
    rw [hz, hz]
    ring
  have hb := sub_eq_zero.mp (hbal i.succ (Fin.succ_ne_zero i))
  change τ = ∑ j : Fin (n + 2), A / (x i.succ - x j) at hb
  rw [Fin.sum_univ_succ] at hb
  let b (j : Fin (n + 2)) : ℝ := 1 / (c * (x i.succ - x j))
  have hk (j : Fin (n + 2)) : A / (x i.succ - x j) = (2 * τ / N) * b j := by
    by_cases hj : x i.succ = x j
    · simp [b, hj]
    · unfold b c
      field_simp [hA.ne', hτ.ne', hN.ne', sub_ne_zero.mpr hj]
  simp_rw [hk] at hb
  rw [← Finset.mul_sum, ← mul_add] at hb
  have hsum : b 0 + ∑ j : Fin (n + 1), b j.succ = N / 2 := by
    apply (mul_left_cancel₀ (show 2 * τ / N ≠ 0 by positivity))
    rw [← hb]
    field_simp [hN.ne']
  have hrest : (∑ j, 1 / (pileUpNormalizedPosition x A τ i -
      pileUpNormalizedPosition x A τ j)) = ∑ j : Fin (n + 1), b j.succ :=
    Finset.sum_congr rfl fun j _ => by rw [hdiff]
  rw [hrest, show 1 / pileUpNormalizedPosition x A τ i = b 0 by rw [hz]]
  exact hsum.symm

private lemma divided_power_pair {m : ℕ} (z : Fin m → ℝ) (hz : Function.Injective z)
    (k : ℕ) (i j : Fin m) :
    (z i ^ (k + 1) - z j ^ (k + 1)) / (z i - z j) =
      (∑ r : Fin (k + 1), z i ^ (r : ℕ) * z j ^ (k - (r : ℕ))) -
        (if i = j then ((k : ℝ) + 1) * z i ^ k else 0) := by
  by_cases hij : i = j
  · subst j
    have h (r : Fin (k + 1)) : z i ^ (r : ℕ) * z i ^ (k - (r : ℕ)) = z i ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
    simp_rw [h]
    simp [nsmul_eq_mul]
  · rw [ite_eq_right hij, sub_zero]
    apply (div_eq_iff (sub_ne_zero.mpr (fun h => hij (hz h)))).2
    rw [Fin.sum_univ_eq_sum_range (fun r => z i ^ r * z j ^ (k - r)) (k + 1)]
    simpa only [Nat.add_sub_cancel] using (geom_sum₂_mul (z i) (z j) (k + 1)).symm

private lemma divided_power_sum {m : ℕ} (z : Fin m → ℝ) (hz : Function.Injective z) (k : ℕ) :
    (∑ i, ∑ j, (z i ^ (k + 1) - z j ^ (k + 1)) / (z i - z j)) =
      (∑ r : Fin (k + 1), (∑ i, z i ^ (r : ℕ)) * (∑ j, z j ^ (k - (r : ℕ)))) -
        ((k : ℝ) + 1) * (∑ i, z i ^ k) := by
  simp_rw [divided_power_pair z hz k, Finset.sum_sub_distrib]
  have hmain :
      (∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin (k + 1), z i ^ (r : ℕ) * z j ^ (k - (r : ℕ))) =
        ∑ r : Fin (k + 1), (∑ i, z i ^ (r : ℕ)) * (∑ j, z j ^ (k - (r : ℕ))) := by
    calc
      _ = ∑ i : Fin m, ∑ r : Fin (k + 1), ∑ j : Fin m, z i ^ (r : ℕ) * z j ^ (k - (r : ℕ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hmain]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]

private lemma reciprocal_symmetrization {m : ℕ} (z : Fin m → ℝ) (k : ℕ) :
    2 * (∑ i, z i ^ (k + 1) * ∑ j, 1 / (z i - z j)) =
      ∑ i, ∑ j, (z i ^ (k + 1) - z j ^ (k + 1)) / (z i - z j) := by
  let K (i j : Fin m) := 1 / (z i - z j)
  have hswap (i j : Fin m) : K j i = -K i j := by
    unfold K
    rw [← neg_sub, div_neg]
  have hone :
      (∑ i : Fin m, ∑ j : Fin m, z j ^ (k + 1) * K i j) =
      -(∑ i : Fin m, ∑ j : Fin m, z i ^ (k + 1) * K i j) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hswap i j, mul_neg]
  change 2 * (∑ i, z i ^ (k + 1) * ∑ j, K i j) = _
  have hpair (i j : Fin m) :
      (z i ^ (k + 1) - z j ^ (k + 1)) / (z i - z j) =
      z i ^ (k + 1) * K i j - z j ^ (k + 1) * K i j := by
    unfold K
    ring
  simp_rw [hpair, Finset.sum_sub_distrib]
  rw [hone]
  simp_rw [← Finset.mul_sum]
  ring

private lemma raw_moment_recurrence {m : ℕ} (z : Fin m → ℝ) (hz : Function.Injective z)
    (hpos : ∀ i, 0 < z i) (hbal : ∀ i, (m : ℝ) / 2 = 1 / z i + ∑ j, 1 / (z i - z j))
    (k : ℕ) :
    (m : ℝ) * (∑ i, z i ^ (k + 1)) =
      (∑ r : Fin (k + 1), (∑ i, z i ^ (r : ℕ)) * (∑ j, z j ^ (k - (r : ℕ)))) +
      (1 - (k : ℝ)) * (∑ i, z i ^ k) := by
  have hterm (i : Fin m) : (m : ℝ) * z i ^ (k + 1) =
      2 * z i ^ k + 2 * (z i ^ (k + 1) * ∑ j, 1 / (z i - z j)) := by
    have hp : z i ^ (k + 1) * (1 / z i) = z i ^ k := by
      rw [pow_succ]
      field_simp [(hpos i).ne']
    have h := congrArg (fun u : ℝ => 2 * (z i ^ (k + 1) * u)) (hbal i)
    simp only [mul_add, hp] at h
    linear_combination h
  have hpairs := reciprocal_symmetrization z k
  calc
    _ = ∑ i, ((m : ℝ) * z i ^ (k + 1)) := by rw [Finset.mul_sum]
    _ = ∑ i, (2 * z i ^ k + 2 * (z i ^ (k + 1) * ∑ j, 1 / (z i - z j))) :=
      Finset.sum_congr rfl fun i _ => hterm i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpairs, divided_power_sum z hz k]
      ring

/-- The normalized empirical measure has unit mass at every index. -/
theorem discretePileUp_moment_zero {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ) :
    pileUpEmpiricalMoment x A τ 0 = 1 := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [pileUpEmpiricalMoment, nsmul_eq_mul, Nat.cast_succ, hN]

/-- Exact moment convolution and inverse-count correction of the finite
reciprocal equilibrium. -/
theorem discretePileUp_moment_recurrence {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ) (k : ℕ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    pileUpEmpiricalMoment x A τ (k + 1) =
      (∑ r : Fin (k + 1), pileUpEmpiricalMoment x A τ r *
        pileUpEmpiricalMoment x A τ (k - r)) +
      (1 - (k : ℝ)) * pileUpEmpiricalMoment x A τ k / ((n : ℝ) + 1) := by
  let N := (n : ℝ) + 1
  let z := pileUpNormalizedPosition x A τ
  let M := pileUpEmpiricalMoment x A τ
  have hN : 0 < N := by positivity
  have hz_lt : StrictMono z := by
    intro i j hij
    change (2 * τ / A * (x i.succ - x 0)) / N < (2 * τ / A * (x j.succ - x 0)) / N
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (sub_lt_sub_right (hx (Fin.succ_lt_succ_iff.mpr hij)) _) (by positivity))
      hN
  have hz_pos (i : Fin (n + 1)) : 0 < z i := by
    change 0 < (2 * τ / A * (x i.succ - x 0)) / N
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr (hx (Fin.succ_pos i)))) hN
  have hb (i : Fin (n + 1)) : ((n + 1 : ℕ) : ℝ) / 2 = 1 / z i + ∑ j, 1 / (z i - z j) := by
    simpa only [Nat.cast_succ] using normalized_balance x A τ hA hτ hbal i
  have hr := raw_moment_recurrence z hz_lt.injective hz_pos hb k
  simp only [Nat.cast_succ] at hr
  have hs (j : ℕ) : (∑ i, z i ^ j) = N * M j := by
    change (∑ i, z i ^ j) = N * ((∑ i, z i ^ j) / N)
    field_simp [hN.ne']
  have hconv :
      (∑ r : Fin (k + 1), (∑ i, z i ^ (r : ℕ)) * (∑ j, z j ^ (k - (r : ℕ)))) =
        N ^ 2 * (∑ r : Fin (k + 1), M r * M (k - r)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [hs, hs]; ring
  rw [hconv, hs (k + 1), hs k] at hr
  change M (k + 1) = (∑ r : Fin (k + 1), M r * M (k - r)) + (1 - (k : ℝ)) * M k / N
  apply (mul_right_cancel₀ (pow_ne_zero 2 hN.ne'))
  field_simp [hN.ne']
  nlinarith only [hr]

/-- Every fixed empirical moment converges to its Catalan value on the
family of actual finite glide equilibria. -/
theorem discretePileUp_moments_tendsto_catalan (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (k : ℕ) :
    Tendsto (fun n => pileUpEmpiricalMoment (x n) A τ k) atTop (𝓝 (catalan k : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
        simpa only [discretePileUp_moment_zero, catalan_zero, Nat.cast_one] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    | succ k =>
        have hsum := tendsto_finsetSum Finset.univ fun (r : Fin (k + 1)) _ =>
          (ih (r : ℕ) r.isLt).mul (ih (k - (r : ℕ)) (by omega))
        have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have hc := ((ih k (Nat.lt_succ_self k)).const_mul (1 - (k : ℝ))).mul
          (tendsto_inv_atTop_zero.comp hN)
        have h := hsum.add hc
        have hval : (∑ r : Fin (k + 1), (catalan r : ℝ) * (catalan (k - r) : ℝ)) =
            (catalan (k + 1) : ℝ) := by
          exact_mod_cast (catalan_succ k).symm
        rw [hval, mul_zero, add_zero] at h
        refine h.congr' (Eventually.of_forall fun n => ?_)
        simpa only [Function.comp_apply, div_eq_mul_inv] using
          (discretePileUp_moment_recurrence (x n) A τ k hA hτ (hx n) (hbal n)).symm

end Coelestis.Elasticity
