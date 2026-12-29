import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# QI-143 · Threshold theorem for concatenated codes: probabilistic concatenation-tree form

Theory. In a concatenated error-correcting scheme each logical block at level `k + 1` is
encoded in `n` blocks of level `k`, and the same code is used at every level. If the code
corrects any `t` failed sub-blocks, a level-`(k + 1)` block can fail only when at least
`t + 1` of its sub-blocks fail. When physical faults are independent with probability `p`,
the union bound over the `(t + 1)`-subsets of sub-blocks gives the recursion
`p_{k+1} ≤ C(n, t+1) · p_k^{t+1}`, and iterating it gives a doubly exponential decrease of the
logical failure probability below the threshold.

Setting and assumptions.
* A depth-`k`, `n`-ary concatenation tree. Its fault configurations are `FaultConfig n k`:
  one Boolean per leaf (`true` = the physical location is faulty).
* Independence: the probability of a configuration is the product Bernoulli weight
  `faultWeight n p k`, with each leaf faulty with probability `p` and fault-free with
  probability `1 - p` (`0 ≤ p ≤ 1` as hypotheses `hp0`, `hp1`).
* A block fails according to an arbitrary decoder `decode : (Fin n → Bool) → Bool`
  applied to the failure pattern of its sub-blocks, the same at every level.
* Counting assumption (hypothesis `hCorrect`): `decode v = true` only if at least `t + 1`
  entries of `v` are `true`, i.e. the code corrects every pattern of at most `t` failed
  sub-blocks.

Results.
* `failureProb_succ_le`: `p_{k+1} ≤ C(n, t+1) · p_k^{t+1}`, derived from independence and
  the counting assumption by a union bound.
* `concatenation_recursion_bound`: the abstract recursion `q_{k+1} ≤ A q_k^{t+1}` implies
  `A q_k^t ≤ (A q_0^t)^{(t+1)^k}`.
* `threshold_concatenation_bound`: `C(n, t+1) · p_k^t ≤ (C(n, t+1) · p^t)^{(t+1)^k}`.
* `threshold_double_exponential` (`t = 1`, distance-3 codes): with `C = C(n, 2)`,
  `p_k ≤ (C p)^{2^k} / C`.
* `threshold_failure_tendsto_zero` (`t = 1`): if `C p < 1` then `p_k → 0`.
* `threshold_failure_tendsto_zero_general`: for `t ≥ 1`, if `C(n, t+1) · p^t < 1`
  then `p_k → 0`. When the coefficient vanishes, every positive level has zero failure probability.
* `majorityFailure_corrects`: for a classical repetition block of length `2t + 1`,
  a strict majority of failed votes implies at least `t + 1` failures, giving `hCorrect`.

Version: the probabilistic concatenation-tree form with independent faults at the leaves
only (the owner-selected reading of the threshold theorem, option B of the 2026-12-21 gap
decisions; option A is `concatenation_recursion_bound`).
Proof sketch: a failed block contains a failed `(t + 1)`-subset of sub-blocks; bound the
indicator by the sum over such subsets, exchange sums, and factor the product weight over
the independent sub-blocks. Iterate with `x_k = A q_k^t`, which satisfies `x_{k+1} ≤ x_k^{t+1}`.
Not covered: fault-tolerant circuits (gates, measurements, state preparation and error
propagation, as in Aharonov–Ben-Or or Aliferis–Gottesman–Preskill), malignant-pair counting
of actual locations, correlated or non-Markovian noise, or a physical estimate of the threshold.
Catalogue id: QI-143. Original work by Claude Opus 5.5 medium. General convergence and
the classical majority decoder with its counting guarantee added by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Filter
open scoped Topology

/-- Fault configurations on the leaves of a depth-`k`, `n`-ary concatenation tree: a single
Boolean at depth `0`, and one depth-`k` configuration per sub-block at depth `k + 1`. -/
def FaultConfig (n : ℕ) : ℕ → Type
  | 0 => Bool
  | k + 1 => Fin n → FaultConfig n k

/-- The finite set of fault configurations. -/
instance FaultConfig.instFintype (n : ℕ) : ∀ k, Fintype (FaultConfig n k)
  | 0 => inferInstanceAs (Fintype Bool)
  | k + 1 =>
    letI : Fintype (FaultConfig n k) := FaultConfig.instFintype n k
    inferInstanceAs (Fintype (Fin n → FaultConfig n k))

/-- Product Bernoulli weight: every leaf is faulty with probability `p`, independently. -/
def faultWeight (n : ℕ) (p : ℝ) : ∀ k, FaultConfig n k → ℝ
  | 0 => fun (b : Bool) => if b then p else 1 - p
  | k + 1 => fun (ω : Fin n → FaultConfig n k) => ∏ i, faultWeight n p k (ω i)

/-- Whether the level-`k` block fails: a leaf fails when it is faulty, and a level-`(k + 1)`
block fails when `decode` declares the failure pattern of its sub-blocks uncorrectable. -/
def blockFails (n : ℕ) (decode : (Fin n → Bool) → Bool) : ∀ k, FaultConfig n k → Bool
  | 0 => fun (b : Bool) => b
  | k + 1 => fun (ω : Fin n → FaultConfig n k) =>
    decode (fun i => blockFails n decode k (ω i))

/-- Failure probability of a level-`k` block under independent leaf faults. -/
def failureProb (n : ℕ) (p : ℝ) (decode : (Fin n → Bool) → Bool) (k : ℕ) : ℝ :=
  ∑ ω : FaultConfig n k, if blockFails n decode k ω then faultWeight n p k ω else 0

/-- The product weights are nonnegative. -/
theorem faultWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (ω : FaultConfig n k), 0 ≤ faultWeight n p k ω := by
  classical
  intro k
  induction k with
  | zero =>
    intro b
    simp only [faultWeight]
    split_ifs <;> linarith
  | succ k ih =>
    intro ω
    show 0 ≤ ∏ i, faultWeight n p k (ω i)
    exact Finset.prod_nonneg (fun i _ => ih (ω i))

/-- The product weights form a probability distribution. -/
theorem sum_faultWeight (n : ℕ) (p : ℝ) :
    ∀ k : ℕ, ∑ ω : FaultConfig n k, faultWeight n p k ω = 1 := by
  intro k
  induction k with
  | zero =>
    show (∑ b : Bool, (if b = true then p else 1 - p)) = 1
    rw [Fintype.sum_bool]
    simp
  | succ k ih =>
    calc ∑ ω : FaultConfig n (k + 1), faultWeight n p (k + 1) ω
        = ∑ ω : Fin n → FaultConfig n k, ∏ i, faultWeight n p k (ω i) :=
          Fintype.sum_equiv
            (Equiv.refl (FaultConfig n (k + 1)) : FaultConfig n (k + 1) ≃ (Fin n → FaultConfig n k))
            _ _ (fun _ => rfl)
      _ = ∏ _i : Fin n, ∑ x : FaultConfig n k, faultWeight n p k x :=
          (Fintype.prod_sum (fun (_ : Fin n) (x : FaultConfig n k) => faultWeight n p k x)).symm
      _ = 1 := by simp only [ih, Finset.prod_const_one]

/-- One level of concatenation: independence of the sub-blocks and the union bound over
the `(t + 1)`-subsets of failed sub-blocks. -/
private lemma block_union_bound {α : Type*} [Fintype α] {n : ℕ} (t : ℕ) (W : α → ℝ)
    (F : α → Bool) (hW : ∀ x, 0 ≤ W x) (hSum : ∑ x, W x = 1)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card) :
    (∑ ω : Fin n → α, if decode (fun i => F (ω i)) = true then ∏ i, W (ω i) else 0)
      ≤ (n.choose (t + 1) : ℝ) * (∑ x, if F x = true then W x else 0) ^ (t + 1) := by
  let g : Finset (Fin n) → Fin n → α → ℝ := fun S i x =>
    if i ∈ S then (if F x = true then W x else 0) else W x
  have hg_nonneg : ∀ S i x, 0 ≤ g S i x := by
    intro S i x
    simp only [g]
    split_ifs <;> first | exact hW x | exact le_refl 0
  have hPoint : ∀ ω : Fin n → α,
      (if decode (fun i => F (ω i)) = true then ∏ i, W (ω i) else 0)
        ≤ ∑ S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)),
            ∏ i, g S i (ω i) := by
    intro ω
    split_ifs with hDec
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hCorrect _ hDec)
      have hSmem : S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hTerm : ∏ i, g S i (ω i) = ∏ i, W (ω i) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        by_cases hi : i ∈ S
        · have hFi : F (ω i) = true := (Finset.mem_filter.mp (hSsub hi)).2
          simp [g, hi, hFi]
        · simp [g, hi]
      rw [← hTerm]
      exact Finset.single_le_sum
        (fun S' _ => Finset.prod_nonneg (fun i _ => hg_nonneg S' i (ω i))) hSmem
    · exact Finset.sum_nonneg
        (fun S _ => Finset.prod_nonneg (fun i _ => hg_nonneg S i (ω i)))
  have hFactor : ∀ (S : Finset (Fin n)) (i : Fin n),
      ∑ x, g S i x = if i ∈ S then (∑ x, if F x = true then W x else 0) else 1 := by
    intro S i
    by_cases hi : i ∈ S
    · simp [g, hi]
    · simp [g, hi, hSum]
  have hInner : ∀ S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)),
      ∑ ω : Fin n → α, ∏ i, g S i (ω i)
        = (∑ x, if F x = true then W x else 0) ^ (t + 1) := by
    intro S hS
    calc ∑ ω : Fin n → α, ∏ i, g S i (ω i)
        = ∏ i, ∑ x, g S i x := (Fintype.prod_sum (fun i x => g S i x)).symm
      _ = ∏ i, (if i ∈ S then (∑ x, if F x = true then W x else 0) else 1) :=
          Finset.prod_congr rfl (fun i _ => hFactor S i)
      _ = ∏ _i ∈ S, (∑ x, if F x = true then W x else 0) :=
          Fintype.prod_ite_mem S (fun _ => ∑ x, if F x = true then W x else 0)
      _ = (∑ x, if F x = true then W x else 0) ^ (t + 1) := by
          rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  calc (∑ ω : Fin n → α, if decode (fun i => F (ω i)) = true then ∏ i, W (ω i) else 0)
      ≤ ∑ ω : Fin n → α, ∑ S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)),
          ∏ i, g S i (ω i) := Finset.sum_le_sum (fun ω _ => hPoint ω)
    _ = ∑ S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)),
          ∑ ω : Fin n → α, ∏ i, g S i (ω i) := Finset.sum_comm
    _ = ∑ _S ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin n)),
          (∑ x, if F x = true then W x else 0) ^ (t + 1) := Finset.sum_congr rfl hInner
    _ = (n.choose (t + 1) : ℝ) * (∑ x, if F x = true then W x else 0) ^ (t + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]

/-- Failure probabilities are nonnegative. -/
theorem failureProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool) (k : ℕ) : 0 ≤ failureProb n p decode k := by
  unfold failureProb
  refine Finset.sum_nonneg (fun ω _ => ?_)
  split_ifs <;> first | exact faultWeight_nonneg hp0 hp1 k ω | exact le_refl 0

/-- At level `0` the failure probability is the physical fault probability. -/
theorem failureProb_zero (n : ℕ) (p : ℝ) (decode : (Fin n → Bool) → Bool) :
    failureProb n p decode 0 = p := by
  show (∑ b : Bool, (if b = true then (if b = true then p else 1 - p) else 0)) = p
  rw [Fintype.sum_bool]
  simp

/-- One level of concatenation: `p_{k+1} ≤ C(n, t+1) · p_k^{t+1}` when the code corrects
every pattern of at most `t` failed sub-blocks and the leaf faults are independent. -/
theorem failureProb_succ_le {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    failureProb n p decode (k + 1)
      ≤ (n.choose (t + 1) : ℝ) * failureProb n p decode k ^ (t + 1) := by
  have hEq : failureProb n p decode (k + 1)
      = ∑ ω : Fin n → FaultConfig n k,
          (if decode (fun i => blockFails n decode k (ω i)) = true
            then ∏ i, faultWeight n p k (ω i) else 0) := by
    unfold failureProb
    exact Fintype.sum_equiv
      (Equiv.refl (FaultConfig n (k + 1)) : FaultConfig n (k + 1) ≃ (Fin n → FaultConfig n k))
      _ _ (fun _ => rfl)
  rw [hEq]
  exact block_union_bound t (faultWeight n p k) (blockFails n decode k)
    (faultWeight_nonneg hp0 hp1 k) (sum_faultWeight n p k) decode hCorrect

/-- The abstract concatenation recursion: `q_{k+1} ≤ A q_k^{t+1}` gives
`A q_k^t ≤ (A q_0^t)^{(t+1)^k}`. -/
theorem concatenation_recursion_bound {A : ℝ} {t : ℕ} (q : ℕ → ℝ) (hA : 0 ≤ A)
    (hq : ∀ k, 0 ≤ q k) (hStep : ∀ k, q (k + 1) ≤ A * q k ^ (t + 1)) (k : ℕ) :
    A * q k ^ t ≤ (A * q 0 ^ t) ^ ((t + 1) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hX : 0 ≤ A * q k ^ t := mul_nonneg hA (pow_nonneg (hq k) t)
    calc A * q (k + 1) ^ t ≤ A * (A * q k ^ (t + 1)) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq (k + 1)) (hStep k) t) hA
      _ = (A * q k ^ t) ^ (t + 1) := by ring
      _ ≤ ((A * q 0 ^ t) ^ ((t + 1) ^ k)) ^ (t + 1) := pow_le_pow_left₀ hX ih (t + 1)
      _ = (A * q 0 ^ t) ^ ((t + 1) ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]

/-- Threshold theorem, concatenation-tree form: with `C = C(n, t+1)`,
`C · p_k^t ≤ (C · p^t)^{(t+1)^k}`. -/
theorem threshold_concatenation_bound {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    (n.choose (t + 1) : ℝ) * failureProb n p decode k ^ t
      ≤ ((n.choose (t + 1) : ℝ) * p ^ t) ^ ((t + 1) ^ k) := by
  have h := concatenation_recursion_bound (fun k => failureProb n p decode k)
    (Nat.cast_nonneg (n.choose (t + 1))) (fun k => failureProb_nonneg hp0 hp1 decode k)
    (fun k => failureProb_succ_le hp0 hp1 decode hCorrect k) k
  simp only [failureProb_zero] at h
  exact h

/-- Threshold theorem for a code correcting one failed sub-block (`t = 1`): with
`C = C(n, 2) > 0`, `p_k ≤ (C p)^{2^k} / C`. -/
theorem threshold_double_exponential {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      2 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    failureProb n p decode k ≤ ((n.choose 2 : ℝ) * p) ^ (2 ^ k) / (n.choose 2 : ℝ) := by
  have hC : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have h := threshold_concatenation_bound (t := 1) hp0 hp1 decode hCorrect k
  have h2 : (1 + 1 : ℕ) = 2 := rfl
  rw [h2, pow_one, pow_one] at h
  rw [le_div_iff₀ hC]
  linarith

/-- Below the threshold `C(n, 2) · p < 1`, the level-`k` failure probability tends to `0`. -/
theorem threshold_failure_tendsto_zero {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      2 ≤ (Finset.univ.filter (fun i => v i = true)).card)
    (hBelow : (n.choose 2 : ℝ) * p < 1) :
    Tendsto (fun k => failureProb n p decode k) atTop (𝓝 0) := by
  have hC : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hr0 : 0 ≤ (n.choose 2 : ℝ) * p := mul_nonneg hC.le hp0
  have hPow : Tendsto (fun k : ℕ => ((n.choose 2 : ℝ) * p) ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hBelow).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hUpper := hPow.div_const (n.choose 2 : ℝ)
  rw [zero_div] at hUpper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun k => failureProb_nonneg hp0 hp1 decode k)
    (fun k => threshold_double_exponential hp0 hp1 hn decode hCorrect k)

/-- For every positive correction radius, the sufficient threshold implies convergence.
When there are too few children to form a failing subset, every positive level is fault-free. -/
theorem threshold_failure_tendsto_zero_general {n t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 1 ≤ t)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card)
    (hBelow : (n.choose (t + 1) : ℝ) * p ^ t < 1) :
    Tendsto (fun k => failureProb n p decode k) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (failureProb_nonneg hp0 hp1 decode k)
  · intro a ha
    by_cases hn : t + 1 ≤ n
    · have hC : (0 : ℝ) < (n.choose (t + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
      have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg hC.le (pow_nonneg hp0 t)) hBelow).comp
        (tendsto_pow_atTop_atTop_of_one_lt (show 1 < t + 1 by omega))
      filter_upwards [hPow.eventually_lt_const (mul_pos hC (pow_pos ha t))] with k hk
      by_contra! h
      exact hk.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h t) hC.le).trans
        (threshold_concatenation_bound hp0 hp1 decode hCorrect k))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h := failureProb_succ_le hp0 hp1 decode hCorrect j
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn), Nat.cast_zero, zero_mul] at h
      exact h.trans_lt ha

/-- Repetition decoding on an odd block. A failed vote means that failed children
outnumber healthy children. The votes describe classical bit flips. -/
def majorityFailure (n : ℕ) (v : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i => v i = false)).card <
    (Finset.univ.filter (fun i => v i = true)).card)

/-- On a block of length two times the correction radius plus one, a strict majority
of failed votes requires at least one more failure than the correction radius. -/
theorem majorityFailure_corrects (t : ℕ) (v : Fin (2 * t + 1) → Bool)
    (hFail : majorityFailure (2 * t + 1) v = true) :
    t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card := by
  have hVotes := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => v i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hVotes
  unfold majorityFailure at hFail
  have hMajority := of_decide_eq_true hFail
  omega

end Coelestis.QuantumInformation
