/- @dashboard
id: shannon_entropy
label: Shannon Entropy
phase: 9
difficulty: medium
blocks: cross_entropy_kl, source_coding
blockedBy:
domain: information_theory
witness_level: intended
desc: Classical Shannon entropy H = -Σ p log p as expected surprisal; bounds 0 ≤ H ≤ log n (uniform maximizes). In-house on Mathlib's Real.negMulLog (the project had only quantum entropy before).
relevance: The classical-information layer the project lacked. Motivated by 3Blue1Brown's "Reinventing Entropy"; feeds the source-coding theorem and anchors the "Compression Is Intelligence, Compiled" paper.
diffRationale: Medium. H_le_log_card is a genuine Jensen argument (concaveOn_negMulLog + le_map_sum, uniform weights). Zero axioms, zero sorry.
ref: Shannon, Bell Syst. Tech. J. 27 (1948); 3Blue1Brown, "Reinventing Entropy" (2026)
url: https://en.wikipedia.org/wiki/Entropy_(information_theory)
links:
  - Entropy (information theory) (Wikipedia) | https://en.wikipedia.org/wiki/Entropy_(information_theory) | wiki
  - Shannon 1948 | https://doi.org/10.1002/j.1538-7305.1948.tb01338.x | paper
  - Compression Is Intelligence, Compiled (paper) | https://physproof.thisness.us/compression-intelligence | paper
  - 3Blue1Brown, Reinventing Entropy (video) | https://www.youtube.com/watch?v=l6DKRf-fAAM | video
integrity: 100
findings: 0
contagion: 0
auditDate: 2026-06-08
-/

/- NARRATIVE
The classical-information foundation the library lacked. PhysProof had deep
algorithmic information theory (Kolmogorov complexity, the Solomonoff prior, an
already-proven Kraft inequality) and quantum entropy (von Neumann, Boltzmann), but
no classical Shannon entropy at all — no H = -Σ pᵢ log pᵢ over a finite
distribution, no information content -log p. This module builds it, motivated by
3Blue1Brown's "Reinventing Entropy", on Mathlib's Real.negMulLog. The headline
theorems are genuine, sorry-free, and axiom-clean: H_eq_expected_surprisal
(entropy is the average per-symbol surprisal -log p — the video's first
definition), H_nonneg, and H_le_log_card (the maximum-entropy bound 0 ≤ H ≤ log n,
proved by Jensen's inequality on the concave negMulLog with uniform weights), with
uniform_maximizes_entropy as the corollary the video's "sloshing" intuition builds
toward. A bits companion Hb = H/log 2 feeds the source-coding theorem downstream.
This is §2's anchor in the companion paper "Compression Is Intelligence, Compiled":
the video's claim that entropy is the average information per symbol, made
kernel-checkable. Every headline declaration is assert_pure_kernel guarded — it
rests on nothing beyond Lean's classical-logic kernel (propext, Classical.choice,
Quot.sound), with zero project axioms.
-/

/- PLAIN
Picture the game of **20 Questions**. The entropy of a message source is the average number of yes/no questions you need to pin down the next symbol — if you ask the smartest possible questions. A near-certain symbol is almost no surprise, so it barely needs a question; a rare one is a big surprise and takes many. Shannon's source-coding limit is the punchline: no code, however clever, can beat that average question-count — it's the true size of the information, the floor under all lossless compression.
confidence: 86
breaks: real codes use whole-bit codewords, so they can run up to one bit per symbol above the ideal question-count (the H ≤ L < H+1 gap); the analogy's "smartest questions" quietly assume you can split a question in fractions.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <circle cx="40" cy="11" r="3" stroke="var(--text2)"/>
  <line x1="38" y1="13" x2="22" y2="27" stroke="var(--green)" stroke-width="2.4"/>
  <circle cx="20" cy="29" r="3.4" fill="var(--green)" stroke="var(--green)"/>
  <line x1="42" y1="13" x2="58" y2="27" stroke="var(--text2)"/>
  <circle cx="60" cy="29" r="3" stroke="var(--text2)"/>
  <line x1="58" y1="31" x2="48" y2="45" stroke="var(--text2)"/>
  <circle cx="46" cy="47" r="3" stroke="var(--text2)"/>
  <line x1="62" y1="31" x2="68" y2="45" stroke="var(--amber)"/>
  <line x1="46" y1="49" x2="40" y2="64" stroke="var(--amber)"/>
  <circle cx="38" cy="66" r="3.4" fill="var(--amber)" stroke="var(--amber)"/>
</svg>
-/

/-
# Classical Shannon entropy (in-house)

`H(p) = -∑ pᵢ log pᵢ = ∑ pᵢ · (-log pᵢ)` — the **average information per
symbol** of a finite probability distribution.  This is the classical
counterpart of PhysProof's existing quantum `vonNeumannEntropy`
(`QuantumDarwinism/DensityOperator.lean`) and quantum-Boltzmann `SQB`
(`CyclicUniverse/BoltzmannEntropy.lean`); the project had no classical
Shannon entropy until this module.

The narrative motivation is 3Blue1Brown's *Reinventing Entropy*
(`Papers/compression-intelligence/`): the information of an event is
`-log p` (the number of bits a perfect compressor would spend on it), and
entropy is the expected information, i.e. the lower bound on how far a
source can be compressed.

Built on `Real.negMulLog x = -x log x` (Mathlib).  We work in **nats**
(`Real.log`) for `H` and provide a **bits** companion `Hb = H / log 2`
(`Real.logb 2`) used by the source-coding theorem.

## Main results (all genuine, sorry-free, axiom-free)
* `FinDist`            — a finite probability distribution over `[Fintype α]`
* `H`, `infoContent`   — entropy (nats) and self-information `-log pᵢ`
* `H_eq_expected_surprisal` — `H = ∑ pᵢ · infoContent`
* `H_nonneg`           — `0 ≤ H`
* `H_uniform_eq_log_card` — uniform distribution has `H = log n`
* `H_le_log_card`      — `H ≤ log n` (Jensen; the max-entropy bound)
* `uniform_maximizes_entropy` — corollary combining the two
-/

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- A finite probability distribution: nonnegative masses summing to one. -/
structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  sum_one : ∑ i, prob i = 1

namespace FinDist

/-- Every mass is `≤ 1` (a single term cannot exceed the total). -/
lemma prob_le_one (d : FinDist α) (i : α) : d.prob i ≤ 1 := by
  have h := Finset.single_le_sum (f := d.prob) (fun j _ => d.nonneg j) (Finset.mem_univ i)
  rwa [d.sum_one] at h

/-- A distribution can only live on a nonempty type (the empty sum is `0 ≠ 1`). -/
lemma card_pos (d : FinDist α) : 0 < Fintype.card α := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  have : ∑ i, d.prob i = 0 := by simp [Finset.univ_eq_empty]
  rw [d.sum_one] at this
  exact one_ne_zero this

/-- Two distributions with the same masses are equal — the `nonneg`/`sum_one`
    fields are propositional, so `prob` determines the structure. (Added
    session 735 for the Gibbs equality case.) -/
@[ext] protected lemma ext {d₁ d₂ : FinDist α}
    (h : ∀ i, d₁.prob i = d₂.prob i) : d₁ = d₂ := by
  obtain ⟨p₁, n₁, s₁⟩ := d₁
  obtain ⟨p₂, n₂, s₂⟩ := d₂
  have hp : p₁ = p₂ := funext h
  subst hp
  rfl

/-- Some symbol carries positive mass (the masses sum to `1 > 0`). (Added
    session 735 for the strict mismatched-code bracket.) -/
lemma exists_pos (d : FinDist α) : ∃ i, 0 < d.prob i := by
  by_contra hall
  push_neg at hall
  have hle : ∑ i, d.prob i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
  rw [d.sum_one] at hle
  norm_num at hle

end FinDist

/-- Self-information / surprisal of symbol `i`, in **nats**: `-log pᵢ`. -/
noncomputable def infoContent (d : FinDist α) (i : α) : ℝ := - Real.log (d.prob i)

/-- Shannon entropy in **nats**: `H(p) = ∑ negMulLog pᵢ = -∑ pᵢ log pᵢ`. -/
noncomputable def H (d : FinDist α) : ℝ := ∑ i, Real.negMulLog (d.prob i)

/-- Shannon entropy in **bits**: `Hb = H / log 2 = -∑ pᵢ log₂ pᵢ`. -/
noncomputable def Hb (d : FinDist α) : ℝ := H d / Real.log 2

/-- **Entropy is expected surprisal**: `H = ∑ pᵢ · infoContent`.
    This is the formula the video derives — entropy as the average,
    over symbols, of the per-symbol information `-log pᵢ`. -/
theorem H_eq_expected_surprisal (d : FinDist α) :
    H d = ∑ i, d.prob i * infoContent d i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [infoContent, Real.negMulLog]
  ring

/-- **Entropy is nonnegative.** Each `negMulLog pᵢ ≥ 0` for `pᵢ ∈ [0,1]`. -/
theorem H_nonneg (d : FinDist α) : 0 ≤ H d := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  exact Real.negMulLog_nonneg (d.nonneg i) (d.prob_le_one i)

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniformDist (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob := fun _ => (1 : ℝ) / Fintype.card α
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- **The uniform distribution has entropy `log n`.** -/
theorem H_uniform_eq_log_card (α : Type*) [Fintype α] [Nonempty α] :
    H (uniformDist α) = Real.log (Fintype.card α) := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold H uniformDist
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, one_div,
    Real.log_inv, neg_mul, mul_neg, neg_neg]
  field_simp

/-- **Maximum-entropy bound: `H ≤ log n`.**

    Jensen's inequality for the concave function `negMulLog` with uniform
    weights `1/n`: `(1/n) ∑ negMulLog pᵢ ≤ negMulLog ((1/n) ∑ pᵢ)
    = negMulLog (1/n) = (1/n) log n`. Multiplying through by `n` gives the
    bound. (Handles `pᵢ = 0` cleanly since `negMulLog 0 = 0` and
    `0 ∈ Set.Ici 0`.) -/
theorem H_le_log_card (d : FinDist α) : H d ≤ Real.log (Fintype.card α) := by
  have hn : 0 < Fintype.card α := d.card_pos
  have hnR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  have hne : (Fintype.card α : ℝ) ≠ 0 := hnR.ne'
  -- Jensen on negMulLog (concave on Ici 0), uniform weights 1/n.
  have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset α))
      (w := fun _ => (1 : ℝ) / Fintype.card α)
      (p := fun i => d.prob i)
      (fun i _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
      (fun i _ => Set.mem_Ici.mpr (d.nonneg i))
  have hpos : (0 : ℝ) < 1 / Fintype.card α := by positivity
  simp only [smul_eq_mul] at hj
  -- LHS = (1/n) * ∑ negMulLog;  inner RHS sum = (1/n) * 1 = 1/n
  rw [← Finset.mul_sum, ← Finset.mul_sum, d.sum_one, mul_one] at hj
  -- hj : (1/n) * (∑ negMulLog) ≤ negMulLog (1/n)
  have hrhs : Real.negMulLog ((1 : ℝ) / Fintype.card α)
      = (1 / Fintype.card α) * Real.log (Fintype.card α) := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hrhs] at hj
  -- hj : (1/n) * (∑ negMulLog) ≤ (1/n) * log n;  cancel the positive factor.
  -- (`H d` is definitionally `∑ negMulLog (d.prob i)`, so `exact` closes up to defeq.)
  exact le_of_mul_le_mul_left hj hpos

/-- **The uniform distribution maximizes entropy.** Combining the two:
    no distribution on `α` has entropy above the uniform's `log n`. -/
theorem uniform_maximizes_entropy (α : Type*) [Fintype α] [Nonempty α]
    (d : FinDist α) : H d ≤ H (uniformDist α) := by
  rw [H_uniform_eq_log_card]; exact H_le_log_card d

/-- The **one-hot (Dirac) distribution** concentrated on `a` — the "fully
    skewed distribution with all of the probability mass concentrated on just
    the one true next token" of *Compression is Intelligence Part 2*
    (20:57–21:17). (Added session 735.) -/
noncomputable def dirac [DecidableEq α] (a : α) : FinDist α where
  prob := fun i => if i = a then 1 else 0
  nonneg := fun i => by split <;> norm_num
  sum_one := by simp

@[simp] lemma dirac_prob [DecidableEq α] (a i : α) :
    (dirac a).prob i = if i = a then 1 else 0 := rfl

/-- **A deterministic (one-hot) source has zero entropy.** The probability-1
    symbol is no surprise; the rest never occur. -/
theorem H_dirac [DecidableEq α] (a : α) : H (dirac a) = 0 := by
  unfold H
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = a <;> simp [hi, Real.negMulLog]

/-- Bits-entropy is nonnegative. -/
theorem Hb_nonneg (d : FinDist α) : 0 ≤ Hb d := by
  unfold Hb
  exact div_nonneg (H_nonneg d) (Real.log_nonneg (by norm_num))

/-- Bits-entropy is bounded by `log₂ n`. -/
theorem Hb_le_logb_card (d : FinDist α) : Hb d ≤ Real.logb 2 (Fintype.card α) := by
  unfold Hb Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff_of_pos_right hlog2]
  exact H_le_log_card d

/-! ### Inline tests (CLAUDE.md principle 6) -/

/-- A concrete two-symbol (fair coin) distribution: `H = log 2` (one bit). -/
noncomputable def fairCoin : FinDist Bool where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

example : H fairCoin = Real.log 2 := by
  unfold H fairCoin
  rw [Fintype.sum_bool]
  simp only [Real.negMulLog]
  have hlog : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hlog]; ring

example : 0 ≤ H fairCoin := H_nonneg fairCoin

#check @H_le_log_card
#check @H_eq_expected_surprisal

/-! ### Honesty guards — the genuine, sorry-free core. -/

assert_no_sorry H_eq_expected_surprisal
assert_no_sorry H_nonneg
assert_no_sorry H_uniform_eq_log_card
assert_no_sorry H_le_log_card
assert_no_sorry uniform_maximizes_entropy
assert_no_sorry H_dirac
assert_no_sorry FinDist.ext
assert_no_sorry FinDist.exists_pos

assert_pure_kernel H_eq_expected_surprisal
assert_pure_kernel H_nonneg
assert_pure_kernel H_le_log_card
assert_pure_kernel uniform_maximizes_entropy

end PhysProof.InformationTheory
