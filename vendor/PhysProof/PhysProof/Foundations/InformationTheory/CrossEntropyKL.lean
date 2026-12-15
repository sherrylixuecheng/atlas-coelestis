/- @dashboard
id: cross_entropy_kl
label: Cross-Entropy & KL Divergence
phase: 9
difficulty: medium
blocks: source_coding
blockedBy: shannon_entropy
domain: information_theory
witness_level: intended
desc: Discrete cross-entropy H(p,q) and KL divergence D_KL(p‖q), with the Gibbs inequality D_KL ≥ 0 proved from Real.log_le_sub_one_of_pos AND (s735, Part 2) its equality case D_KL = 0 iff p = q from the strict bound, the IsLeast packaging (H(p) is the least achievable cross-entropy, attained only at q = p), the one-hot collapse H(δₐ,q) = -log q(a), the CE↔KL same-minimizer equivalence (the distillation ponder), and exact-arithmetic asymmetry witnesses (3 ≠ 4, 243 ≠ 256). Mathlib's KL is measure-theoretic only — this is the finite/Fintype layer, built fresh.
relevance: The mathematical heart of "the LLM pre-training loss is cross-entropy, and its floor is the true entropy." Gibbs (D_KL ≥ 0) makes cross-entropy ≥ entropy; the s735 equality case makes the video's "one key point" (minimum at q = p, minimum value H(p)) a two-sided theorem. Anchors §3 of the Compression-Is-Intelligence paper (V2.0 §6).
diffRationale: Medium. The Gibbs core is the standard log x ≤ x-1 argument summed over the alphabet; the equality case runs the strict bound log x < x-1 (x ≠ 1) through sum_eq_zero_iff_of_nonneg, handling the p=0 support edge cleanly. Zero axioms, zero sorry.
ref: Cover & Thomas, Elements of Information Theory (2006); Gibbs' inequality; Kullback & Leibler (1951); 3Blue1Brown, "Reinventing Entropy" (2026); 3Blue1Brown, "But what is cross-entropy?" (2026)
url: https://en.wikipedia.org/wiki/Gibbs%27_inequality
links:
  - Gibbs' inequality (Wikipedia) | https://en.wikipedia.org/wiki/Gibbs%27_inequality | wiki
  - Kullback–Leibler divergence (Wikipedia) | https://en.wikipedia.org/wiki/Kullback%E2%80%93Leibler_divergence | wiki
  - Compression Is Intelligence, Compiled (paper) | https://physproof.thisness.us/compression-intelligence | paper
  - 3Blue1Brown, Reinventing Entropy (video, Part 1) | https://www.youtube.com/watch?v=l6DKRf-fAAM | video
  - 3Blue1Brown, But what is cross-entropy? (video, Part 2) | https://www.youtube.com/watch?v=GlYgs6v2YfU | video
  - Kullback & Leibler 1951: On Information and Sufficiency | https://doi.org/10.1214/aoms/1177729694 | paper
integrity: 100
findings: 0
contagion: 0
auditDate: 2026-06-08
-/

/- NARRATIVE
The mathematical heart of "the LLM pre-training loss is cross-entropy, and its
floor is the true entropy." This module defines discrete cross-entropy
H(p,q) = -Σ pᵢ log qᵢ and the Kullback–Leibler divergence D_KL(p‖q) = Σ pᵢ log(pᵢ/qᵢ)
over finite distributions, and proves the Gibbs inequality D_KL ≥ 0. A notable
build choice: Mathlib's KullbackLeibler is measure-theoretic only (klDiv via
Radon–Nikodym derivatives), with no discrete Fintype sum and no discrete Gibbs —
so the finite layer is built fresh on the elementary bound log x ≤ x - 1
(Real.log_le_sub_one_of_pos), applied pointwise and summed over the alphabet,
handling the zero-probability support edge cleanly. The consequences are the
decomposition H(p,q) = H(p) + D_KL(p‖q) and gibbs_inequality H(p) ≤ H(p,q).
Session 735 (3Blue1Brown Part 2, "But what is cross-entropy?") closed the
converse that V1.0 recorded as "classical, not formalized": klDivD_eq_zero_iff
proves D_KL(p‖q) = 0 iff p = q from the STRICT elementary bound log x < x - 1
(x ≠ 1), so the video's "one key point" — cross-entropy is minimized exactly at
q = p, with minimum value H(p) — is now a two-sided theorem
(crossEntropy_isLeast, crossEntropy_eq_H_iff, gibbs_strict). The same session
added the one-hot collapse crossEntropy_dirac (the identity behind "cross-entropy
loss" as next-token NLL), the distillation ponder crossEntropy_isMinOn_iff_klDivD
(CE and KL share every minimizer — they differ by the teacher's entropy), and
exact-arithmetic asymmetry witnesses where the kernel decides order-sensitivity
via 3 ≠ 4 and 243 ≠ 256. This is what makes cross-entropy bottom out at the
entropy: a model minimising next-token cross-entropy is driving D_KL toward zero
against an irreducible floor H(p). It anchors §3 and §6 of "Compression Is
Intelligence, Compiled". The genuine theorems are assert_pure_kernel guarded; the
honest precondition (q has full support) is a real hypothesis, not a smuggled
conclusion.
-/

/- PLAIN
Imagine packing your luggage using a sizing guide written for *someone else's* wardrobe — you always waste some space, and you waste the least only when the guide happens to match your own clothes. This file proves exactly that for **information**: the bits you must spend to describe real data split into a fixed floor (the data's own true unpredictability, the entropy) plus a waste stacked on top that is **never negative** and — since session 735, in both directions — is **exactly zero precisely when** your predictive model matches the data; any mismatch strictly overpays. It also proves the guide-swap is not symmetric (packing A's clothes by B's guide wastes a different amount than the reverse — the checker verifies this by comparing 243 against 256), and that grading yourself against a single certain answer collapses the whole formula to "how surprised were you by the truth".
confidence: 85
breaks: The two-bar floor-plus-waste split faithfully shows H(p,q)=H(p)+D_KL with D_KL≥0 and the s735 equality case, but not the logarithmic, summed-per-symbol structure that produces those quantities, and the "sizing guide" image gives no hint why the asymmetry lands on integer comparisons like 3⁵ vs 2⁸.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <line x1="12" y1="68" x2="66" y2="68" stroke="var(--text2)"/>
  <line x1="14" y1="40" x2="62" y2="40" stroke="var(--text2)" stroke-dasharray="3 3"/>
  <rect x="18" y="40" width="12" height="28" fill="var(--green)" stroke="var(--green)"/>
  <rect x="50" y="40" width="12" height="28" fill="var(--green)" stroke="var(--green)"/>
  <rect x="50" y="24" width="12" height="16" fill="var(--amber)" stroke="var(--amber)"/>
  <line x1="68" y1="24" x2="68" y2="40" stroke="var(--amber)"/>
  <line x1="65" y1="24" x2="71" y2="24" stroke="var(--amber)"/>
  <line x1="65" y1="40" x2="71" y2="40" stroke="var(--amber)"/>
</svg>
-/

/-
# Cross-entropy and KL divergence (in-house, discrete)

Mathlib's `InformationTheory.KullbackLeibler` is measure-theoretic
(`klDiv μ ν` via Radon–Nikodym derivatives); there is no finite
`Fintype`-sum discrete KL and no discrete Gibbs inequality.  This module
builds the finite layer fresh on the elementary inequality
`Real.log x ≤ x - 1` (`Real.log_le_sub_one_of_pos`).

* `crossEntropy p q = -∑ pᵢ log qᵢ` — the cost (nats) of coding source `p`
  with a code optimal for `q`.
* `klDivD p q = ∑ pᵢ log (pᵢ / qᵢ)` — the discrete Kullback–Leibler divergence.
* `klDivD_nonneg` — **Gibbs' inequality** `0 ≤ D_KL(p‖q)`.
* `crossEntropy_eq_H_add_kl` — `H(p,q) = H(p) + D_KL(p‖q)`.
* `gibbs_inequality` — `H(p) ≤ H(p,q)`.
* `klDivD_eq_zero_iff`, `gibbs_strict`, `crossEntropy_isLeast` — **the
  equality case** (session 735, Part 2): `D_KL(p‖q) = 0` iff `p = q`; a
  mismatch strictly overpays; `H(p)` is the least achievable cross-entropy.
* `crossEntropy_dirac` — the one-hot collapse behind "cross-entropy loss".
* `crossEntropy_isMinOn_iff_klDivD` — CE and KL share every minimizer.
* `crossEntropy_asymm_witness`, `klDivD_asymm_witness` — order matters,
  by exact kernel arithmetic (`3 ≠ 4`, `243 ≠ 256`).

All theorems take a genuine full-support hypothesis on `q`
(`∀ i, 0 < q.prob i`) — without it `log qᵢ` is `log 0 = 0` junk and the
identities are false.  This is an honest precondition, not a smuggled
conclusion.
-/

import PhysProof.Foundations.InformationTheory.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Extr
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

set_option linter.style.longLine false

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- **Cross-entropy** (nats): `H(p,q) = -∑ pᵢ log qᵢ`. -/
noncomputable def crossEntropy (p q : FinDist α) : ℝ :=
  - ∑ i, p.prob i * Real.log (q.prob i)

/-- **Discrete Kullback–Leibler divergence**: `D_KL(p‖q) = ∑ pᵢ log (pᵢ/qᵢ)`.
    (In-house; distinct from Mathlib's measure-theoretic `klDiv`.) -/
noncomputable def klDivD (p q : FinDist α) : ℝ :=
  ∑ i, p.prob i * Real.log (p.prob i / q.prob i)

/-- **Per-symbol Gibbs bound**: `pᵢ - qᵢ ≤ pᵢ·log (pᵢ/qᵢ)` for `pᵢ ≥ 0`,
    `qᵢ > 0` (from `log x ≤ x - 1` applied to `qᵢ/pᵢ`, flipped via
    `log (qᵢ/pᵢ) = -log (pᵢ/qᵢ)`). Extracted from `klDivD_nonneg` in
    session 735 so the equality case can reuse it. -/
lemma sub_le_mul_log_div {pi qi : ℝ} (hpi : 0 ≤ pi) (hqi : 0 < qi) :
    pi - qi ≤ pi * Real.log (pi / qi) := by
  rcases hpi.eq_or_lt with hpi0 | hpi0
  · -- pi = 0:  -qᵢ ≤ 0
    rw [← hpi0]; simp only [zero_sub, zero_mul]
    linarith [hqi.le]
  · have hpne : pi ≠ 0 := hpi0.ne'
    have hqne : qi ≠ 0 := hqi.ne'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqi hpi0)
    have hflip : Real.log (qi / pi) = - Real.log (pi / qi) := by
      rw [Real.log_div hqne hpne, Real.log_div hpne hqne]; ring
    have hcancel : pi * (qi / pi) = qi := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpne]
    rw [hflip] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpi0.le
    nlinarith [hmul, hcancel]

/-- **STRICT per-symbol Gibbs bound at a genuine mismatch**: if `pᵢ, qᵢ > 0`
    and `pᵢ ≠ qᵢ` then `pᵢ - qᵢ < pᵢ·log (pᵢ/qᵢ)`, from the strict elementary
    bound `log x < x - 1` for `x ≠ 1` (`Real.log_lt_sub_one_of_pos`). The
    engine of the Gibbs EQUALITY case (session 735 / Part 2). -/
lemma sub_lt_mul_log_div {pi qi : ℝ} (hpi : 0 < pi) (hqi : 0 < qi)
    (hne : pi ≠ qi) : pi - qi < pi * Real.log (pi / qi) := by
  have hpne : pi ≠ 0 := hpi.ne'
  have hqne : qi ≠ 0 := hqi.ne'
  have hx1 : qi / pi ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hpne] at h1
    exact hne h1.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hqi hpi) hx1
  have hflip : Real.log (qi / pi) = - Real.log (pi / qi) := by
    rw [Real.log_div hqne hpne, Real.log_div hpne hqne]; ring
  have hcancel : pi * (qi / pi) = qi := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpne]
  rw [hflip] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hpi
  nlinarith [hmul, hcancel]

/-- **Gibbs' inequality: `0 ≤ D_KL(p‖q)`** for a full-support `q`.

    Per-symbol, `pᵢ - qᵢ ≤ pᵢ log (pᵢ/qᵢ)` (`sub_le_mul_log_div`); summing
    gives `0 = ∑ (pᵢ - qᵢ) ≤ ∑ pᵢ log (pᵢ/qᵢ) = D_KL`. -/
theorem klDivD_nonneg (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    0 ≤ klDivD p q := by
  have key : ∀ i ∈ (Finset.univ : Finset α),
      p.prob i - q.prob i ≤ p.prob i * Real.log (p.prob i / q.prob i) :=
    fun i _ => sub_le_mul_log_div (p.nonneg i) (hq i)
  calc (0 : ℝ) = ∑ i, (p.prob i - q.prob i) := by
              rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
    _ ≤ ∑ i, p.prob i * Real.log (p.prob i / q.prob i) := Finset.sum_le_sum key
    _ = klDivD p q := rfl

/-- **`H(p,q) = H(p) + D_KL(p‖q)`** — cross-entropy decomposes into the
    source entropy plus the divergence of the model from the source. -/
theorem crossEntropy_eq_H_add_kl (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    crossEntropy p q = H p + klDivD p q := by
  have hterm : ∀ i ∈ (Finset.univ : Finset α),
      - (p.prob i * Real.log (q.prob i))
        = Real.negMulLog (p.prob i) + p.prob i * Real.log (p.prob i / q.prob i) := by
    intro i _
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    · rw [← hpi]; simp [Real.negMulLog]
    · have hpne : p.prob i ≠ 0 := hpi.ne'
      have hqne : q.prob i ≠ 0 := (hq i).ne'
      rw [Real.negMulLog, Real.log_div hpne hqne]; ring
  unfold crossEntropy H klDivD
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hterm

/-- **Gibbs' inequality, entropy form: `H(p) ≤ H(p,q)`.**
    Coding the source `p` with any model `q` costs at least the source's
    own entropy; the slack is exactly `D_KL(p‖q) ≥ 0`. -/
theorem gibbs_inequality (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    H p ≤ crossEntropy p q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  linarith [klDivD_nonneg p q hq]

/-- **Self cross-entropy is entropy**: `H(p,p) = H(p)` (full-support `p`). -/
theorem crossEntropy_self (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    crossEntropy p p = H p := by
  rw [crossEntropy_eq_H_add_kl p p hp]
  have : klDivD p p = 0 := by
    unfold klDivD
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [div_self (hp i).ne', Real.log_one, mul_zero]
  rw [this, add_zero]

/-! ## Part 2 additions (session 735)

3Blue1Brown's *But what is cross-entropy? | Compression is Intelligence
Part 2* (2026-07-16) makes the minimum-at-truth property "the one key point
about cross-entropy that I want you to remember from this video"
(12:02–12:46). V1.0 above proved the inequality half (`gibbs_inequality`)
and left the converse as "morally iff `p = q`". This section closes it:

* `klDivD_eq_zero_iff` / `crossEntropy_eq_H_iff` — the **equality case**:
  the divergence vanishes iff the model IS the source.
* `gibbs_strict` / `klDivD_pos` — every genuine mismatch strictly overpays.
* `crossEntropy_isLeast` — the key property packaged: over full-support
  models, `H(p)` is the least achievable cross-entropy, attained at `q = p`.
* `crossEntropy_dirac` / `klDivD_dirac` — the **one-hot collapse** (video
  20:57–21:17): against a Dirac target, cross-entropy IS `-log q(true)`.
* `crossEntropy_isMinOn_iff_klDivD` — the distillation ponder (33:19):
  swapping cross-entropy for KL divergence changes no minimizer.
* `crossEntropy_asymm_witness` / `klDivD_asymm_witness` — order matters
  (video 10:17, 32:37), witnessed with dyadic rationals so the kernel
  decides asymmetry by exact integer arithmetic (`3 ≠ 4`, `243 ≠ 256`). -/

/-- **`D_KL(p‖p) = 0`**, with NO support hypothesis — the `pᵢ = 0` terms are
    `0·log (0/0) = 0` under Lean's conventions. -/
theorem klDivD_self (p : FinDist α) : klDivD p p = 0 := by
  unfold klDivD
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with hpi | hpi
  · rw [← hpi]; simp
  · rw [div_self hpi.ne', Real.log_one, mul_zero]

/-- **The Gibbs EQUALITY case** — the video's key property made two-sided:
    for a full-support model `q`, the divergence vanishes **iff** `p = q`.

    Forward direction: the per-symbol slacks
    `pᵢ log (pᵢ/qᵢ) - (pᵢ - qᵢ) ≥ 0` sum to `D_KL - 0 = 0`, so each vanishes;
    at any index with `pᵢ = 0` this forces `qᵢ = 0` (impossible under full
    support), and at `pᵢ > 0` the STRICT bound `sub_lt_mul_log_div` forbids
    `pᵢ ≠ qᵢ`. V1.0 recorded this converse as "classical, not formalized";
    session 735 formalizes it. -/
theorem klDivD_eq_zero_iff (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    klDivD p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hslack : ∑ i, (p.prob i * Real.log (p.prob i / q.prob i)
        - (p.prob i - q.prob i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i, (p.prob i - q.prob i) = 0 := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
      have h2 : ∑ i, p.prob i * Real.log (p.prob i / q.prob i) = 0 := h0
      rw [h1, h2]; norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (sub_le_mul_log_div (p.nonneg i) (hq i)))).mp
        hslack
    refine FinDist.ext fun i => ?_
    have hi := hall i (Finset.mem_univ i)
    have hiq : p.prob i * Real.log (p.prob i / q.prob i)
        = p.prob i - q.prob i := by linarith [hi]
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    · -- pᵢ = 0 would force qᵢ = 0, against full support.
      exfalso
      rw [← hpi] at hiq
      simp only [zero_mul, zero_sub] at hiq
      linarith [hq i]
    · by_contra hne
      exact absurd hiq
        (ne_of_gt (by linarith [sub_lt_mul_log_div hpi (hq i) hne]))
  · rintro rfl
    exact klDivD_self p

/-- **Strict positivity at any genuine mismatch**: `p ≠ q → 0 < D_KL(p‖q)`. -/
theorem klDivD_pos (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) (hne : p ≠ q) :
    0 < klDivD p q :=
  lt_of_le_of_ne (klDivD_nonneg p q hq)
    (fun h => hne ((klDivD_eq_zero_iff p q hq).mp h.symm))

/-- **The compact form is the difference** (video ponder #1, 32:58): the
    KL divergence is exactly cross-entropy minus entropy — the wasted cost of
    the mismatched code over the true floor. -/
theorem klDivD_eq_crossEntropy_sub_H (p q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) : klDivD p q = crossEntropy p q - H p := by
  rw [crossEntropy_eq_H_add_kl p q hq]; ring

/-- `H(p,p) = H(p)` with NO support hypothesis (`0·log 0 = 0` on both sides).
    Strengthens `crossEntropy_self`. -/
theorem crossEntropy_self' (p : FinDist α) : crossEntropy p p = H p := by
  unfold crossEntropy H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring

/-- **Cross-entropy equals its floor iff the model IS the source.** -/
theorem crossEntropy_eq_H_iff (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    crossEntropy p q = H p ↔ p = q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  constructor
  · intro h
    exact (klDivD_eq_zero_iff p q hq).mp (by linarith)
  · rintro rfl
    rw [klDivD_self]; ring

/-- **Strict Gibbs**: a mismatched full-support model strictly overpays. -/
theorem gibbs_strict (p q : FinDist α) (hq : ∀ i, 0 < q.prob i)
    (hne : p ≠ q) : H p < crossEntropy p q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  linarith [klDivD_pos p q hq hne]

/-- **The video's "one key point", packaged** (12:02–12:46): fixing a
    full-support source `p` and ranging over full-support models `q`, the
    cross-entropy attains a least value, that least value is `H(p)`, and it
    is attained at `q = p` (uniquely, by `crossEntropy_eq_H_iff`). This is
    the green lower-envelope curve of the video's animation. -/
theorem crossEntropy_isLeast (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    IsLeast ((crossEntropy p) '' {q : FinDist α | ∀ i, 0 < q.prob i})
      (H p) := by
  constructor
  · exact ⟨p, hp, crossEntropy_self' p⟩
  · rintro x ⟨q, hq, rfl⟩
    exact gibbs_inequality p q hq

/-- **The one-hot collapse** (video 20:57–21:17): cross-entropy against the
    Dirac distribution at `a` is exactly the surprisal of `a` under the
    model — "all of the zeros cancel most of the things out, and all you're
    left with is the negative log of the probability the model gives to the
    true next token." This is the identity behind calling next-token NLL
    "cross-entropy loss". -/
theorem crossEntropy_dirac [DecidableEq α] (a : α) (q : FinDist α) :
    crossEntropy (dirac a) q = - Real.log (q.prob a) := by
  unfold crossEntropy
  congr 1
  simp only [dirac_prob, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ a (fun i => Real.log (q.prob i))]
  simp

/-- KL divergence against a one-hot target is the same surprisal (its entropy
    floor is zero, by `H_dirac`). -/
theorem klDivD_dirac [DecidableEq α] (a : α) (q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) :
    klDivD (dirac a) q = - Real.log (q.prob a) := by
  rw [klDivD_eq_crossEntropy_sub_H (dirac a) q hq, crossEntropy_dirac,
    H_dirac]
  ring

/-- **The distillation ponder, answered** (video 33:19: "what would happen if
    instead you used the KL divergence?"): nothing, as far as the student is
    concerned. On any class `S` of full-support student distributions, a
    student minimizes the cross-entropy to the teacher iff it minimizes the
    KL divergence — the two objectives differ by `H(teacher)`, a constant in
    the student. -/
theorem crossEntropy_isMinOn_iff_klDivD (t : FinDist α) {S : Set (FinDist α)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s.prob i) {s₀ : FinDist α} (hs₀ : s₀ ∈ S) :
    IsMinOn (fun s => crossEntropy t s) S s₀ ↔
      IsMinOn (fun s => klDivD t s) S s₀ := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h s hs
    have hcmp := h s hs
    rw [crossEntropy_eq_H_add_kl t s (hS s hs),
      crossEntropy_eq_H_add_kl t s₀ (hS s₀ hs₀)] at hcmp
    linarith
  · intro h s hs
    have hcmp := h s hs
    rw [crossEntropy_eq_H_add_kl t s (hS s hs),
      crossEntropy_eq_H_add_kl t s₀ (hS s₀ hs₀)]
    linarith

/-! ### Asymmetry witnesses (video 10:17 and 32:37)

The video's 90/10-vs-50/50 example involves `log 0.9`, which no kernel
decides exactly. The dyadic-rational stand-in `(1/4, 3/4)` exhibits the same
phenomenon with EXACT arithmetic: cross-entropy asymmetry reduces to
`3 ≠ 4`, KL asymmetry to `243 ≠ 256` (i.e. `3⁵ ≠ 2⁸`). -/

/-- The skew coin `(1/4, 3/4)` over `Fin 2`. -/
noncomputable def skewCoin : FinDist (Fin 2) where
  prob := ![1/4, 3/4]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

/-- Coding the skew coin with the uniform code costs exactly one bit
    (`log 2` nats) per symbol — the weights cannot matter when both
    codewords have the same length (video 08:52–09:14). -/
lemma crossEntropy_skew_flat :
    crossEntropy skewCoin (uniformDist (Fin 2)) = Real.log 2 := by
  unfold crossEntropy skewCoin uniformDist
  rw [Fin.sum_univ_two]
  have h2 : Real.log ((1 : ℝ) / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  norm_num [h2]
  ring

/-- Coding the fair coin with the skew code costs `2·log 2 - (log 3)/2` nats
    per symbol — strictly more than one bit. -/
lemma crossEntropy_flat_skew :
    crossEntropy (uniformDist (Fin 2)) skewCoin
      = 2 * Real.log 2 - Real.log 3 / 2 := by
  unfold crossEntropy skewCoin uniformDist
  rw [Fin.sum_univ_two]
  have h4 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  norm_num [h4, h34]
  ring

/-- **Cross-entropy is order-sensitive** (video 10:17: "notice how much order
    matters here") — a strict concrete gap; the kernel decides it via
    `3 < 4`. -/
theorem crossEntropy_asymm_witness :
    crossEntropy skewCoin (uniformDist (Fin 2))
      < crossEntropy (uniformDist (Fin 2)) skewCoin := by
  rw [crossEntropy_skew_flat, crossEntropy_flat_skew]
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

/-- Cross-entropy is not symmetric: a concrete witness pair. -/
theorem crossEntropy_not_symmetric :
    ∃ p q : FinDist (Fin 2), crossEntropy p q ≠ crossEntropy q p :=
  ⟨uniformDist (Fin 2), skewCoin, ne_of_gt crossEntropy_asymm_witness⟩

/-- `D_KL(skew‖flat) = (3/4)·log 3 - log 2` — the wasted nats of coding the
    skew coin uniformly. -/
lemma klDivD_skew_flat :
    klDivD skewCoin (uniformDist (Fin 2))
      = (3 / 4) * Real.log 3 - Real.log 2 := by
  unfold klDivD skewCoin uniformDist
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  have e1 : (1 / 4 : ℝ) / ((1 : ℝ) / 2) = 1 / 2 := by norm_num
  have e2 : (3 / 4 : ℝ) / ((1 : ℝ) / 2) = 3 / 2 := by norm_num
  have h2 : Real.log ((1 : ℝ) / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  have h32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [e1, e2, h2, h32]
  ring

/-- `D_KL(flat‖skew) = log 2 - (log 3)/2` — the wasted nats of coding the
    fair coin with the skew code. -/
lemma klDivD_flat_skew :
    klDivD (uniformDist (Fin 2)) skewCoin
      = Real.log 2 - Real.log 3 / 2 := by
  unfold klDivD skewCoin uniformDist
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  have e1 : ((1 : ℝ) / 2) / (1 / 4 : ℝ) = 2 := by norm_num
  have e2 : ((1 : ℝ) / 2) / (3 / 4 : ℝ) = 2 / 3 := by norm_num
  have h23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [e1, e2, h23]
  ring

/-- **KL divergence is asymmetric** (video 32:37: "it's not exactly a
    difference though") — a strict concrete gap; after clearing logs the
    kernel decides it via `243 < 256`, i.e. `3⁵ < 2⁸`. -/
theorem klDivD_asymm_witness :
    klDivD skewCoin (uniformDist (Fin 2))
      < klDivD (uniformDist (Fin 2)) skewCoin := by
  rw [klDivD_skew_flat, klDivD_flat_skew]
  have h : Real.log 243 < Real.log 256 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log 243 = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  have h2 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

/-- KL divergence is not symmetric: a concrete witness pair. -/
theorem klDivD_not_symmetric :
    ∃ p q : FinDist (Fin 2), klDivD p q ≠ klDivD q p :=
  ⟨skewCoin, uniformDist (Fin 2), ne_of_lt klDivD_asymm_witness⟩

/-! ### Inline tests (CLAUDE.md principle 6) -/

example (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) : H p ≤ crossEntropy p q :=
  gibbs_inequality p q hq

-- The equality case instantiates: on the fair coin, KL to itself is zero,
-- and any full-support q with klDivD = 0 IS the coin.
example (q : FinDist Bool) (hq : ∀ i, 0 < q.prob i)
    (h : klDivD fairCoin q = 0) : fairCoin = q :=
  (klDivD_eq_zero_iff fairCoin q hq).mp h

example : klDivD fairCoin fairCoin = 0 := klDivD_self fairCoin

#check @klDivD_nonneg
#check @crossEntropy_eq_H_add_kl
#check @klDivD_eq_zero_iff
#check @crossEntropy_isLeast
#check @crossEntropy_dirac

/-! ### Honesty guards — genuine, sorry-free, axiom-free core. -/

assert_no_sorry klDivD_nonneg
assert_no_sorry crossEntropy_eq_H_add_kl
assert_no_sorry gibbs_inequality
assert_no_sorry crossEntropy_self

-- Part 2 layer (session 735)
assert_no_sorry klDivD_eq_zero_iff
assert_no_sorry klDivD_pos
assert_no_sorry gibbs_strict
assert_no_sorry crossEntropy_eq_H_iff
assert_no_sorry crossEntropy_isLeast
assert_no_sorry crossEntropy_dirac
assert_no_sorry klDivD_dirac
assert_no_sorry crossEntropy_isMinOn_iff_klDivD
assert_no_sorry crossEntropy_asymm_witness
assert_no_sorry klDivD_asymm_witness

assert_pure_kernel klDivD_nonneg
assert_pure_kernel crossEntropy_eq_H_add_kl
assert_pure_kernel gibbs_inequality
assert_pure_kernel klDivD_eq_zero_iff
assert_pure_kernel gibbs_strict
assert_pure_kernel crossEntropy_isLeast
assert_pure_kernel crossEntropy_dirac
assert_pure_kernel crossEntropy_asymm_witness
assert_pure_kernel klDivD_asymm_witness

end PhysProof.InformationTheory
