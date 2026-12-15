/- @dashboard
id: info_joint_distribution
label: Joint Distributions & Mutual Information
phase: 9
difficulty: medium
blocks: qd_diagonal_entropy
blockedBy: shannon_entropy, cross_entropy_kl
domain: information_theory
witness_level: intended
desc: Joint finite distributions — marginals, independent products, and classical mutual information I(X;Y) = H(X) + H(Y) - H(X,Y). Proves I ≥ 0 (via an absolute-continuity strengthening of the discrete Gibbs inequality, no support hypothesis), I ≤ H(X) and I ≤ H(Y) (conditioning reduces entropy, hypothesis-free termwise proof), the identity I = D_KL(joint ‖ product-of-marginals), entropy additivity H(p⊗q) = H(p) + H(q), and I(p⊗q) = 0 for independent products.
relevance: The classical joint-information layer between Shannon entropy and the quantum Darwinism modules. Mutual information is the quantity every fragment-redundancy statement in QuantumDarwinism/ is ABOUT (fragmentMutualInfo mirrors I(S:F) at the oracle level); this module gives the honest classical ground truth those oracles are modeled on, and feeds the diagonal-density Shannon bridge (qd_diagonal_entropy).
diffRationale: Medium. The marginal-collapse sums and the KL identity are careful but elementary Fintype.sum_prod_type bookkeeping; the content is the absolute-continuity Gibbs variant (the product of marginals vanishes only where the joint does, so no full-support hypothesis is needed anywhere in the headline theorems) and the termwise log-monotonicity proof of subadditivity. Zero axioms, zero sorry.
ref: Shannon, Bell Syst. Tech. J. 27 (1948); Cover & Thomas, Elements of Information Theory (2006), Ch. 2
url: https://en.wikipedia.org/wiki/Mutual_information
links:
  - Mutual information (Wikipedia) | https://en.wikipedia.org/wiki/Mutual_information | wiki
  - Shannon 1948 | https://doi.org/10.1002/j.1538-7305.1948.tb01338.x | paper
  - Cover & Thomas, Elements of Information Theory (2006) | https://doi.org/10.1002/047174882X | textbook
integrity: 100
findings: 0
contagion: 0
-/

/- NARRATIVE
The classical joint-information layer the tree lacked. ShannonEntropy.lean gave
single-variable entropy H and CrossEntropyKL.lean gave the two-distribution
comparison quantities (cross-entropy, discrete KL, Gibbs), but nothing in the
library could yet say "these two random variables share this much information."
This module builds joint distributions over product types: the marginals
FinDist.fst / FinDist.snd (sum out the other coordinate), the independent
product FinDist.prod, and mutual information I = H(fst) + H(snd) - H(joint).
The headline theorems are all hypothesis-free — stronger than the textbook
statements that assume full support. mutualInfo_eq_klDivD_prod identifies I as
the KL divergence from the joint to the product of its own marginals; the
absolute-continuity Gibbs variant klDivD_nonneg_of_absolutelyContinuous (the
product of marginals vanishes only where the joint does) then gives I ≥ 0 with
no positivity hypothesis at all. Subadditivity H(marginal) ≤ H(joint) is proved
termwise from log-monotonicity (a joint cell never carries more mass than its
marginal row), giving I ≤ H(X) and I ≤ H(Y) unconditionally. Entropy additivity
H(p⊗q) = H(p) + H(q) falls out of Mathlib's negMulLog_mul, and I(p⊗q) = 0
closes the circle: independence is exactly zero shared information. Every
headline is assert_pure_kernel guarded.
-/

/- PLAIN
Two newspapers in one town. Reading both every day costs some attention (the
joint entropy); reading each alone costs its own attention (the marginal
entropies). **Mutual information is the overlap in their coverage** — the
stories you effectively read twice: add the two solo costs and subtract the
cost of reading both. This file proves the overlap can never be negative (two
papers cannot "anti-share" news), that the overlap can never exceed either
paper's own coverage, and that when the papers are run independently — one
reporting only weather, the other only sports — the overlap is exactly zero.
confidence: 88
breaks: the "stories read twice" picture suggests counting discrete shared
items, but mutual information is a log-weighted average over all outcome pairs
— overlap lives in probabilities, not in a list of stories; and the analogy
gives no hint that the nonnegativity proof runs through comparing the true
joint paper to a counterfactual independent edition (the KL divergence).
-/

/-
# Joint distributions, marginals, and mutual information (in-house, discrete)

Built on `FinDist` (ShannonEntropy.lean) and the discrete Gibbs machinery
(CrossEntropyKL.lean).

* `FinDist.fst`, `FinDist.snd` — marginals of a joint distribution.
* `FinDist.prod`  — the independent product `p ⊗ q`.
* `mutualInfo d = H d.fst + H d.snd - H d` — classical mutual information.
* `klDivD_nonneg_of_absolutelyContinuous` — Gibbs under absolute continuity
  (`q i = 0 → p i = 0`), strengthening `klDivD_nonneg`'s full-support form.
* `mutualInfo_eq_klDivD_prod` — `I(d) = D_KL(d ‖ d.fst ⊗ d.snd)`.
* `mutualInfo_nonneg` — `0 ≤ I`, **no support hypothesis** (the product of
  marginals vanishes only where the joint does).
* `H_fst_le_H`, `H_snd_le_H` — marginal entropy ≤ joint entropy.
* `mutualInfo_le_H_left`, `mutualInfo_le_H_right` — `I ≤ H(X)`, `I ≤ H(Y)`.
* `crossEntropy_prod_marginals` — `H(d, fst ⊗ snd) = H(fst) + H(snd)`.
* `H_prod` — additivity `H (p.prod q) = H p + H q` (`Real.negMulLog_mul`).
* `mutualInfo_prod` — independent products share zero information.

Design note: the ≤ bounds are proved TERMWISE from log-monotonicity rather
than through `gibbs_inequality`, because the latter would impose a
full-support hypothesis the statements do not need — the hypothesis-free
forms are strictly stronger. The Gibbs/KL route survives in
`mutualInfo_nonneg`, upgraded to the absolute-continuity variant.
-/

import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

set_option autoImplicit false

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

/-! ## Part I: Marginals and the independent product -/

namespace FinDist

/-- The **first marginal** of a joint distribution: sum out the second
    coordinate. -/
noncomputable def fst (d : FinDist (α × β)) : FinDist α where
  prob := fun a => ∑ b, d.prob (a, b)
  nonneg := fun a => Finset.sum_nonneg fun b _ => d.nonneg _
  sum_one := by rw [← Fintype.sum_prod_type]; exact d.sum_one

/-- The **second marginal** of a joint distribution: sum out the first
    coordinate. -/
noncomputable def snd (d : FinDist (α × β)) : FinDist β where
  prob := fun b => ∑ a, d.prob (a, b)
  nonneg := fun b => Finset.sum_nonneg fun a _ => d.nonneg _
  sum_one := by rw [← Fintype.sum_prod_type_right]; exact d.sum_one

@[simp] lemma fst_prob (d : FinDist (α × β)) (a : α) :
    d.fst.prob a = ∑ b, d.prob (a, b) := rfl

@[simp] lemma snd_prob (d : FinDist (α × β)) (b : β) :
    d.snd.prob b = ∑ a, d.prob (a, b) := rfl

/-- A joint cell never outweighs its row: `d(a,b) ≤ d.fst(a)`. -/
lemma prob_le_fst (d : FinDist (α × β)) (a : α) (b : β) :
    d.prob (a, b) ≤ d.fst.prob a :=
  Finset.single_le_sum (f := fun b' => d.prob (a, b'))
    (fun _ _ => d.nonneg _) (Finset.mem_univ b)

/-- A joint cell never outweighs its column: `d(a,b) ≤ d.snd(b)`. -/
lemma prob_le_snd (d : FinDist (α × β)) (a : α) (b : β) :
    d.prob (a, b) ≤ d.snd.prob b :=
  Finset.single_le_sum (f := fun a' => d.prob (a', b))
    (fun _ _ => d.nonneg _) (Finset.mem_univ a)

/-- The **independent product** `p ⊗ q`: the joint distribution with
    `(p ⊗ q)(a,b) = p(a)·q(b)`. -/
noncomputable def prod (p : FinDist α) (q : FinDist β) : FinDist (α × β) where
  prob := fun x => p.prob x.1 * q.prob x.2
  nonneg := fun x => mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_one, mul_one]
    exact p.sum_one

@[simp] lemma prod_prob (p : FinDist α) (q : FinDist β) (x : α × β) :
    (p.prod q).prob x = p.prob x.1 * q.prob x.2 := rfl

/-- The first marginal of an independent product recovers the first factor. -/
@[simp] theorem fst_prod (p : FinDist α) (q : FinDist β) : (p.prod q).fst = p := by
  refine FinDist.ext fun a => ?_
  show ∑ b, p.prob a * q.prob b = p.prob a
  rw [← Finset.mul_sum, q.sum_one, mul_one]

/-- The second marginal of an independent product recovers the second factor. -/
@[simp] theorem snd_prod (p : FinDist α) (q : FinDist β) : (p.prod q).snd = q := by
  refine FinDist.ext fun b => ?_
  show ∑ a, p.prob a * q.prob b = q.prob b
  rw [← Finset.sum_mul, p.sum_one, one_mul]

end FinDist

/-! ## Part II: Marginal-collapse sum identities

Weighted sums against a function of one coordinate collapse to that marginal
— pure `Fintype.sum_prod_type` bookkeeping, no positivity anywhere. -/

/-- `∑_{(a,b)} d(a,b)·g(a) = ∑_a d.fst(a)·g(a)`. -/
lemma sum_prob_mul_fst (d : FinDist (α × β)) (g : α → ℝ) :
    ∑ x : α × β, d.prob x * g x.1 = ∑ a, d.fst.prob a * g a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ∑ b, d.prob (a, b) * g a = d.fst.prob a * g a
  rw [FinDist.fst_prob, Finset.sum_mul]

/-- `∑_{(a,b)} d(a,b)·g(b) = ∑_b d.snd(b)·g(b)`. -/
lemma sum_prob_mul_snd (d : FinDist (α × β)) (g : β → ℝ) :
    ∑ x : α × β, d.prob x * g x.2 = ∑ b, d.snd.prob b * g b := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  show ∑ a, d.prob (a, b) * g b = d.snd.prob b * g b
  rw [FinDist.snd_prob, Finset.sum_mul]

/-- First-marginal entropy, re-expressed as a sum over the joint alphabet. -/
lemma H_fst_eq_neg_sum (d : FinDist (α × β)) :
    H d.fst = -∑ x : α × β, d.prob x * Real.log (d.fst.prob x.1) := by
  rw [sum_prob_mul_fst d (fun a => Real.log (d.fst.prob a))]
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.negMulLog]; ring

/-- Second-marginal entropy, re-expressed as a sum over the joint alphabet. -/
lemma H_snd_eq_neg_sum (d : FinDist (α × β)) :
    H d.snd = -∑ x : α × β, d.prob x * Real.log (d.snd.prob x.2) := by
  rw [sum_prob_mul_snd d (fun b => Real.log (d.snd.prob b))]
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [Real.negMulLog]; ring

/-- Entropy in the `-∑ p log p` shape (for any finite alphabet). -/
lemma H_eq_neg_sum {γ : Type*} [Fintype γ] (d : FinDist γ) :
    H d = -∑ i, d.prob i * Real.log (d.prob i) := by
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring

/-! ## Part III: Mutual information -/

/-- **Classical mutual information** (nats):
    `I(d) = H(fst) + H(snd) - H(joint)` — the information the two coordinates
    of a joint distribution share. -/
noncomputable def mutualInfo (d : FinDist (α × β)) : ℝ :=
  H d.fst + H d.snd - H d

/-- **Gibbs' inequality under absolute continuity**: `0 ≤ D_KL(p‖q)` whenever
    `q` vanishes only where `p` does (`q i = 0 → p i = 0`). Strengthens
    `klDivD_nonneg`, whose full-support hypothesis `∀ i, 0 < q i` is the
    special case with no vanishing at all. The extra case costs one line:
    at an index with `qᵢ = 0` (hence `pᵢ = 0`) the per-symbol slack is
    `0 - 0 ≤ 0·log(0/0) = 0`. -/
theorem klDivD_nonneg_of_absolutelyContinuous (p q : FinDist α)
    (hac : ∀ i, q.prob i = 0 → p.prob i = 0) : 0 ≤ klDivD p q := by
  have key : ∀ i ∈ (Finset.univ : Finset α),
      p.prob i - q.prob i ≤ p.prob i * Real.log (p.prob i / q.prob i) := by
    intro i _
    rcases (q.nonneg i).eq_or_lt with hqi | hqi
    · rw [← hqi, hac i hqi.symm]
      simp
    · exact sub_le_mul_log_div (p.nonneg i) hqi
  calc (0 : ℝ) = ∑ i, (p.prob i - q.prob i) := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
    _ ≤ ∑ i, p.prob i * Real.log (p.prob i / q.prob i) := Finset.sum_le_sum key
    _ = klDivD p q := rfl

/-- **Mutual information IS a KL divergence**:
    `I(d) = D_KL(d ‖ d.fst ⊗ d.snd)` — the divergence of the true joint from
    the independent counterfactual built from its own marginals. No support
    hypothesis: at a vanishing joint cell both sides' terms are `0`, and at a
    positive cell both marginals are automatically positive
    (`prob_le_fst` / `prob_le_snd`). -/
theorem mutualInfo_eq_klDivD_prod (d : FinDist (α × β)) :
    mutualInfo d = klDivD d (d.fst.prod d.snd) := by
  unfold mutualInfo klDivD
  rw [H_fst_eq_neg_sum, H_snd_eq_neg_sum, H_eq_neg_sum]
  have hterm : ∀ x ∈ (Finset.univ : Finset (α × β)),
      d.prob x * Real.log (d.prob x / (d.fst.prod d.snd).prob x)
        = d.prob x * Real.log (d.prob x)
          - (d.prob x * Real.log (d.fst.prob x.1)
             + d.prob x * Real.log (d.snd.prob x.2)) := by
    intro x _
    rcases (d.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hf : 0 < d.fst.prob x.1 := lt_of_lt_of_le hpos (d.prob_le_fst x.1 x.2)
      have hs : 0 < d.snd.prob x.2 := lt_of_lt_of_le hpos (d.prob_le_snd x.1 x.2)
      have hprod : (d.fst.prod d.snd).prob x
          = d.fst.prob x.1 * d.snd.prob x.2 := rfl
      rw [hprod, Real.log_div hpos.ne' (mul_pos hf hs).ne',
        Real.log_mul hf.ne' hs.ne']
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- **Mutual information is nonnegative** — with NO support hypothesis.
    Via `mutualInfo_eq_klDivD_prod` and the absolute-continuity Gibbs bound:
    the product of marginals vanishes only where the joint does. -/
theorem mutualInfo_nonneg (d : FinDist (α × β)) : 0 ≤ mutualInfo d := by
  rw [mutualInfo_eq_klDivD_prod]
  refine klDivD_nonneg_of_absolutelyContinuous d _ fun x hx => ?_
  have hx' : d.fst.prob x.1 * d.snd.prob x.2 = 0 := hx
  rcases mul_eq_zero.mp hx' with h | h
  · exact le_antisymm (h ▸ d.prob_le_fst x.1 x.2) (d.nonneg x)
  · exact le_antisymm (h ▸ d.prob_le_snd x.1 x.2) (d.nonneg x)

/-! ## Part IV: Subadditivity — marginal entropy ≤ joint entropy

Proved termwise: a joint cell never outweighs its row/column, and `log` is
monotone, so `d(x)·log d(x) ≤ d(x)·log (marginal)` cell by cell. This route
needs no support hypothesis (a `gibbs_inequality` route would). -/

/-- **The first marginal never carries more entropy than the joint.** -/
theorem H_fst_le_H (d : FinDist (α × β)) : H d.fst ≤ H d := by
  rw [H_fst_eq_neg_sum, H_eq_neg_sum, neg_le_neg_iff]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (d.prob_le_fst x.1 x.2)) hpos.le

/-- **The second marginal never carries more entropy than the joint.** -/
theorem H_snd_le_H (d : FinDist (α × β)) : H d.snd ≤ H d := by
  rw [H_snd_eq_neg_sum, H_eq_neg_sum, neg_le_neg_iff]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (d.prob_le_snd x.1 x.2)) hpos.le

/-- **`I ≤ H(X)`**: shared information cannot exceed the first coordinate's
    own entropy. Equivalent to `H_snd_le_H` (conditioning reduces entropy). -/
theorem mutualInfo_le_H_left (d : FinDist (α × β)) :
    mutualInfo d ≤ H d.fst := by
  unfold mutualInfo
  linarith [H_snd_le_H d]

/-- **`I ≤ H(Y)`**: shared information cannot exceed the second coordinate's
    own entropy. Equivalent to `H_fst_le_H`. -/
theorem mutualInfo_le_H_right (d : FinDist (α × β)) :
    mutualInfo d ≤ H d.snd := by
  unfold mutualInfo
  linarith [H_fst_le_H d]

/-! ## Part V: Independent products -/

/-- **Coding a joint source against its independence counterfactual costs
    exactly the two marginal entropies**: `H(d, fst ⊗ snd) = H(fst) + H(snd)`.
    No support hypothesis (vanishing joint cells contribute `0` to all three
    sums). With `crossEntropy_eq_H_add_kl` this is the textbook
    `I = H(X) + H(Y) - H(X,Y)` read as cross-entropy bookkeeping. -/
theorem crossEntropy_prod_marginals (d : FinDist (α × β)) :
    crossEntropy d (d.fst.prod d.snd) = H d.fst + H d.snd := by
  unfold crossEntropy
  rw [H_fst_eq_neg_sum, H_snd_eq_neg_sum, ← neg_add, ← Finset.sum_add_distrib,
    neg_inj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hf : 0 < d.fst.prob x.1 := lt_of_lt_of_le hpos (d.prob_le_fst x.1 x.2)
    have hs : 0 < d.snd.prob x.2 := lt_of_lt_of_le hpos (d.prob_le_snd x.1 x.2)
    have hprod : (d.fst.prod d.snd).prob x
        = d.fst.prob x.1 * d.snd.prob x.2 := rfl
    rw [hprod, Real.log_mul hf.ne' hs.ne']
    ring

/-- **Entropy is additive over independent products**:
    `H(p ⊗ q) = H(p) + H(q)`. Via `Real.negMulLog_mul` (which is
    unconditional — both sides vanish when either factor does). -/
theorem H_prod (p : FinDist α) (q : FinDist β) :
    H (p.prod q) = H p + H q := by
  unfold H
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a ∈ (Finset.univ : Finset α),
      ∑ b, Real.negMulLog ((p.prod q).prob (a, b))
        = Real.negMulLog (p.prob a) + p.prob a * ∑ b, Real.negMulLog (q.prob b) := by
    intro a _
    have hterm : ∀ b ∈ (Finset.univ : Finset β),
        Real.negMulLog ((p.prod q).prob (a, b))
          = q.prob b * Real.negMulLog (p.prob a)
            + p.prob a * Real.negMulLog (q.prob b) :=
      fun b _ => Real.negMulLog_mul (p.prob a) (q.prob b)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      q.sum_one, one_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
    p.sum_one, one_mul]

/-- **Independent coordinates share zero information**: `I(p ⊗ q) = 0`. -/
theorem mutualInfo_prod (p : FinDist α) (q : FinDist β) :
    mutualInfo (p.prod q) = 0 := by
  unfold mutualInfo
  rw [FinDist.fst_prod, FinDist.snd_prod, H_prod]
  ring

/-! ### Inline tests (CLAUDE.md principle 6) -/

/-- The uniform joint on `Fin 2 × Fin 2` as an independent product of two
    uniform (fair-coin-like) factors. -/
noncomputable def uniformPair : FinDist (Fin 2 × Fin 2) :=
  (uniformDist (Fin 2)).prod (uniformDist (Fin 2))

example : mutualInfo uniformPair = 0 := mutualInfo_prod _ _

example : 0 ≤ mutualInfo uniformPair := mutualInfo_nonneg _

example : uniformPair.fst = uniformDist (Fin 2) := FinDist.fst_prod _ _

example : H uniformPair = Real.log 2 + Real.log 2 := by
  rw [uniformPair, H_prod, H_uniform_eq_log_card]
  norm_num

-- The product of two fair coins has marginal probabilities 1/2 · 1/2 = 1/4.
example : (fairCoin.prod fairCoin).prob (true, false) = 1 / 4 := by
  rw [FinDist.prod_prob]
  show (1 : ℝ) / 2 * (1 / 2) = 1 / 4
  norm_num

example (d : FinDist (Fin 2 × Fin 3)) : mutualInfo d ≤ H d.fst :=
  mutualInfo_le_H_left d

#check @mutualInfo
#check @mutualInfo_nonneg
#check @mutualInfo_eq_klDivD_prod
#check @mutualInfo_le_H_left
#check @mutualInfo_le_H_right
#check @H_prod
#check @mutualInfo_prod
#check @klDivD_nonneg_of_absolutelyContinuous

/-! ### Honesty guards — genuine, sorry-free, axiom-free core. -/

assert_no_sorry klDivD_nonneg_of_absolutelyContinuous
assert_no_sorry mutualInfo_eq_klDivD_prod
assert_no_sorry mutualInfo_nonneg
assert_no_sorry H_fst_le_H
assert_no_sorry H_snd_le_H
assert_no_sorry mutualInfo_le_H_left
assert_no_sorry mutualInfo_le_H_right
assert_no_sorry crossEntropy_prod_marginals
assert_no_sorry H_prod
assert_no_sorry mutualInfo_prod
assert_no_sorry FinDist.fst_prod
assert_no_sorry FinDist.snd_prod

assert_pure_kernel klDivD_nonneg_of_absolutelyContinuous
assert_pure_kernel mutualInfo_eq_klDivD_prod
assert_pure_kernel mutualInfo_nonneg
assert_pure_kernel H_fst_le_H
assert_pure_kernel H_snd_le_H
assert_pure_kernel mutualInfo_le_H_left
assert_pure_kernel mutualInfo_le_H_right
assert_pure_kernel crossEntropy_prod_marginals
assert_pure_kernel H_prod
assert_pure_kernel mutualInfo_prod

end PhysProof.InformationTheory
