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
  sorry

/-- The product weights form a probability distribution. -/
theorem sum_faultWeight (n : ℕ) (p : ℝ) :
    ∀ k : ℕ, ∑ ω : FaultConfig n k, faultWeight n p k ω = 1 := by
  sorry

/-- Failure probabilities are nonnegative. -/
theorem failureProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool) (k : ℕ) : 0 ≤ failureProb n p decode k := by
  sorry

/-- At level `0` the failure probability is the physical fault probability. -/
theorem failureProb_zero (n : ℕ) (p : ℝ) (decode : (Fin n → Bool) → Bool) :
    failureProb n p decode 0 = p := by
  sorry

/-- One level of concatenation: `p_{k+1} ≤ C(n, t+1) · p_k^{t+1}` when the code corrects
every pattern of at most `t` failed sub-blocks and the leaf faults are independent. -/
theorem failureProb_succ_le {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    failureProb n p decode (k + 1)
      ≤ (n.choose (t + 1) : ℝ) * failureProb n p decode k ^ (t + 1) := by
  sorry

/-- The abstract concatenation recursion: `q_{k+1} ≤ A q_k^{t+1}` gives
`A q_k^t ≤ (A q_0^t)^{(t+1)^k}`. -/
theorem concatenation_recursion_bound {A : ℝ} {t : ℕ} (q : ℕ → ℝ) (hA : 0 ≤ A)
    (hq : ∀ k, 0 ≤ q k) (hStep : ∀ k, q (k + 1) ≤ A * q k ^ (t + 1)) (k : ℕ) :
    A * q k ^ t ≤ (A * q 0 ^ t) ^ ((t + 1) ^ k) := by
  sorry

/-- Threshold theorem, concatenation-tree form: with `C = C(n, t+1)`,
`C · p_k^t ≤ (C · p^t)^{(t+1)^k}`. -/
theorem threshold_concatenation_bound {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    (n.choose (t + 1) : ℝ) * failureProb n p decode k ^ t
      ≤ ((n.choose (t + 1) : ℝ) * p ^ t) ^ ((t + 1) ^ k) := by
  sorry

/-- Threshold theorem for a code correcting one failed sub-block (`t = 1`): with
`C = C(n, 2) > 0`, `p_k ≤ (C p)^{2^k} / C`. -/
theorem threshold_double_exponential {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      2 ≤ (Finset.univ.filter (fun i => v i = true)).card) (k : ℕ) :
    failureProb n p decode k ≤ ((n.choose 2 : ℝ) * p) ^ (2 ^ k) / (n.choose 2 : ℝ) := by
  sorry

/-- Below the threshold `C(n, 2) · p < 1`, the level-`k` failure probability tends to `0`. -/
theorem threshold_failure_tendsto_zero {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      2 ≤ (Finset.univ.filter (fun i => v i = true)).card)
    (hBelow : (n.choose 2 : ℝ) * p < 1) :
    Tendsto (fun k => failureProb n p decode k) atTop (𝓝 0) := by
  sorry

/-- For every positive correction radius, the sufficient threshold implies convergence.
When there are too few children to form a failing subset, every positive level is fault-free. -/
theorem threshold_failure_tendsto_zero_general {n t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 1 ≤ t)
    (decode : (Fin n → Bool) → Bool)
    (hCorrect : ∀ v : Fin n → Bool, decode v = true →
      t + 1 ≤ (Finset.univ.filter (fun i => v i = true)).card)
    (hBelow : (n.choose (t + 1) : ℝ) * p ^ t < 1) :
    Tendsto (fun k => failureProb n p decode k) atTop (𝓝 0) := by
  sorry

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
  sorry

end Coelestis.QuantumInformation
