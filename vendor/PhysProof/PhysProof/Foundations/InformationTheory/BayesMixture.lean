/- @dashboard
id: bayes_mixture
label: Bayes Mixture (posterior, information gain, Lindley's zero set)
phase: 10
difficulty: easy
blocks:
blockedBy: shannon_entropy, cross_entropy_kl, info_joint_distribution
witness_level: intended
domain: information_theory
desc: The first Bayesian layer in this tree over the in-house finite-distribution (FinDist) subtree, as infrastructure. ONE definition set — mixJoint (joint of observation and hypothesis from a prior w and a likelihood K), evidence, bayesUpdate (posterior), infoGain (KL of posterior against prior), and the total joint form condSnd / bayesSurprise, with bayesSurprise_mixJoint identifying the two forms — and the textbook facts about it. H_mixJoint is the entropy chain rule for a channel joint; expected_bayesSurprise_eq_mutualInfo says the evidence-weighted mean of KL(posterior ‖ prior) is the mutual information (Lindley 1956, Definition 2); klDivD_eq_zero_iff_of_ac is the equality case of Gibbs under absolute continuity; mutualInfo_eq_zero_iff_indep and boring_iff_live_hypotheses_agree give Lindley's Theorem 1 in finite form: the expected reward is zero exactly when every hypothesis the prior has not ruled out predicts the same outcome law, and interesting_iff_live_hypotheses_disagree is the positive half. boring_for_every_observer_iff: an outcome law p on X has zero mutual information under every joint on X × X with that outcome marginal iff H p = 0 (the right-to-left half holds for any hypothesis type). The reveal lemmas (one point-mass hypothesis per outcome) carry the model-cost accounting: that observer's surprise equals the cost of naming its hypothesis, so surprise minus model cost is zero, and on a product law its predictive surprise is zero. Everything is finite, textbook, and stated under the agent's own mixture.
relevance: Schmidhuber's 2009 paper names, in S4.3, a curiosity reward measured as the relative entropy between a learner's prior and posterior. This module compiles the hypothesis-space reading of that sentence over FinDist and proves the standard facts a later curiosity-reward module will import instead of re-declaring (three scoping probes each carried their own copy of these definitions). It also gives the paper's S3.5 "two extreme examples" one condition on that reading: the expected Bayesian reward vanishes exactly when the live hypotheses agree, which covers a learner with nothing left to distinguish and a channel that distinguishes nothing. Reuses H_eq_expected_surprisal, infoContent, mutualInfo, mutualInfo_eq_klDivD_prod, mutualInfo_nonneg, mutualInfo_le_H_left, H_prod, H_dirac, klDivD_self, klDivD_nonneg_of_absolutelyContinuous, sub_le_mul_log_div and sub_lt_mul_log_div from Foundations/InformationTheory (plus FinDist basics such as dirac, prod and exists_pos); no in-tree definition is re-declared. Two results overlap in-tree statements: klDivD_eq_zero_iff_of_ac generalises the in-tree klDivD_eq_zero_iff (full support of q replaced by absolute continuity), and the right-to-left half of mutualInfo_eq_zero_iff_indep has the content of the in-tree mutualInfo_prod, re-derived here through the row-wise zero set rather than by calling that lemma.
diffRationale: Easy. The chain rule is Real.negMulLog_mul plus Fintype.sum_prod_type_right; the expected-KL identity is the in-tree mutualInfo_eq_klDivD_prod read row by row; the equality case of Gibbs is the in-tree strict per-symbol slack sub_lt_mul_log_div with the zero rows handled by absolute continuity; the live-hypotheses iff is independence plus cancellation on the prior's support. Several identities are definitional (mutualInfo is DEFINED in tree as H fst + H snd - H joint) or bookkeeping and their docstrings say so. Zero sorrys, zero axioms, every theorem assert_pure_kernel-guarded.
ref: Schmidhuber, "Simple Algorithmic Theory of Subjective Beauty, Novelty, Surprise, Interestingness, Attention, Curiosity, Creativity, Art, Science, Music, Jokes", Journal of the Society of Instrument and Control Engineers 48(1):21-32 (2009), S3.5 and S4.3; Lindley, "On a Measure of the Information Provided by an Experiment", The Annals of Mathematical Statistics 27(4), 986-1005 (1956), Definition 2 and Theorem 1
url: https://doi.org/10.11499/sicejl.48.21
links:
  - Schmidhuber 2009, Simple Algorithmic Theory of Subjective Beauty, Novelty, Surprise, ... (J. SICE 48(1)) | https://doi.org/10.11499/sicejl.48.21 | paper
  - Lindley 1956, On a Measure of the Information Provided by an Experiment | https://doi.org/10.1214/aoms/1177728069 | paper
  - Storck, Hochreiter & Schmidhuber 1995, Reinforcement Driven Information Acquisition in Nondeterministic Environments (author copy) | https://people.idsia.ch/~juergen/icann95new.pdf | paper
-/

/- NARRATIVE
Section 4.3 of Schmidhuber's 2009 paper describes a 1995 variant of the
curiosity reward: "The curiosity reward is again proportional to the
predictor's surprise / information gain, this time measured as the
Kullback-Leibler distance between the learning predictor's subjective
probability distributions before and after new observations - the relative
entropy between its prior and posterior." (Quotations of the paper in this
file omit its numeric reference markers.) This module compiles one reading of
that sentence over the in-house finite distributions, and proves the textbook
facts about it. It is infrastructure: one definition set for later modules to
reuse, where three scoping probes each carried their own copy.

THE DEFINITION SET. A learner is a prior `w` over finitely many hypotheses and
a likelihood `K` sending each hypothesis to a law on finitely many outcomes.
`mixJoint w K` is the joint law of (outcome, hypothesis); `evidence w K x` is
the probability the learner gives outcome `x`; `bayesUpdate w K x h` is the
posterior; `infoGain w K x h` is the Kullback-Leibler divergence of the
posterior from the prior, the S4.3 reward on the hypothesis-space reading. For
an arbitrary joint the same objects are `condSnd` and `bayesSurprise`, total by
the convention that an outcome of zero evidence has surprise zero;
`condSnd_mixJoint`, `bayesSurprise_mixJoint` and
`bayesSurprise_mixJoint_of_not_pos` say the two forms are one definition.

TEXTBOOK IDENTITIES. `H_mixJoint` is the entropy chain rule for a channel
joint. `expected_bayesSurprise_eq_mutualInfo` says that the evidence-weighted
mean of the reward is the mutual information between outcome and hypothesis;
this is Lindley 1956, Definition 2: his form (8) is the left side, and his
symmetric form (10) is the right side once the in-tree
`mutualInfo_eq_klDivD_prod` rewrites the entropy-defined `mutualInfo` as a
divergence from the product of the marginals. `expected_infoGain_eq_mutualInfo`
is the same statement in channel form. Because `mutualInfo` is DEFINED in tree
as H fst + H snd - H joint, the decomposition
`H_fst_mixJoint_eq_mutualInfo_add_condEntropy` is that definition plus the
chain rule and is labelled definitional;
`expected_infoContent_eq_expected_bayesSurprise_add_condEntropy` restates it
literally in terms of the pointwise surprisal and the pointwise reward.

THE ZERO SET. `klDivD_eq_zero_iff_of_ac` is the equality case of Gibbs'
inequality under absolute continuity (the in-tree version needs full support,
which a prior with a ruled-out hypothesis does not have).
`bayesSurprise_eq_zero_iff` and `infoGain_eq_zero_iff` are its pointwise
consequences, `mutualInfo_eq_zero_iff_indep` the global one.
`boring_iff_live_hypotheses_agree` is then Lindley 1956, Theorem 1, in finite
form: the expected reward is zero if and only if all hypotheses of positive
prior weight have the same outcome law. `interesting_iff_live_hypotheses_disagree`
is the contrapositive with strict positivity.

Section 3.5 of the paper gives "two extreme examples of uninteresting,
unsurprising, boring data", an agent that stays in the dark and an agent in
front of white noise, and says "In both cases the data is boring as it does
not allow for further compression progress." On the S4.3 reading compiled
here both extremes fall under the one condition above: a learner with a single
live hypothesis (`mutualInfo_mixJoint_of_one_live`) and a channel whose law
ignores the hypothesis (`mutualInfo_mixJoint_const`) are two instances of the
live hypotheses agreeing. They do not exhaust the condition (several live
hypotheses may share one law while a hypothesis of zero prior weight differs),
and reading "stays in the dark" as "one live hypothesis" is this module's
Bayesian reading, not a statement about a compressor. This is a scope
condition on the S4.3 reading. It is not a counter-model to S3.5, whose notion
of boring is defined by compression progress and is not formalised in this
file.

OBSERVER DEPENDENCE AND ITS PRICE. `boring_for_every_observer_iff`: an outcome
law `p` on `X` has zero mutual information under every joint on `X × X` with
first marginal `p` if and only if `H p = 0` (the right-to-left half,
`boring_for_every_observer_of_H_zero`, holds for any hypothesis type). For any
other law some observer has positive expected reward; the witness is
`reveal p`, the observer with one point-mass hypothesis per outcome, for which
`mutualInfo_reveal` gives `H p`. Two
accounting lemmas say what that reward is worth. `bayesSurprise_reveal_eq_model_cost`
and `reveal_surprise_minus_model_cost`: the reveal observer's surprise at `x`
equals the cost of naming the hypothesis `x` under its prior, so surprise minus
model cost is zero. `reveal_prod_hypothesis_info_vs_predictive_surprise`: if
S4.3's distributions "before and after" are read as predictive laws for the
next outcome, the reveal observer of a product law has predictive surprise
zero at every first outcome while its hypothesis-space information is
`H p + H q`. (`predictive_surprise_zero_of_product_law` is the same zero for
any observer whose pair law is a product; it is `bayesSurprise_prod` after one
rewrite, because the predictive reading depends on the pair law alone.)

ATTRIBUTION. Everything here is textbook. Expected KL of posterior against
prior equals mutual information, and it is zero if and only if the outcome law
does not depend on the hypothesis: Lindley 1956, Definition 2 and Theorem 1.
The same identity (expected information gain as the mutual information between
hypothesis and observation) is stated by Sun, Gomez and Schmidhuber
(arXiv:1103.5708), who date the measuring of learning progress by
Kullback-Leibler divergence to the 1950s, citing Lindley and one other
work. The name "Bayesian surprise" for the divergence of posterior from prior
follows Itti and Baldi, whom S4.3 also mentions (not consulted at source). Mutual
information zero if and only if independent, and I(X;X) = H(X), are standard
(Cover and Thomas, Elements of Information Theory; not consulted at source).
What this module adds is a kernel-checked finite statement of these facts with
no full-support hypothesis; it adds no mathematics.

WHAT IS NOT CLAIMED. (1) No novelty and no correction of the paper. (2) Every
expectation is under the agent's own mixture, with weights `evidence w K x`;
no true environment appears, and nothing is said about a misspecified world.
(3) The 1995 paper that S4.3 cites (Storck, Hochreiter and Schmidhuber)
uses, among its progress measures, a Kullback-Leibler distance between
successive estimates of a transition row; this module formalises the
posterior-against-prior reading over a hypothesis class, which is one reading
of the 2009 sentence, and the predictive companion lemma is included because
the sentence admits both. (4) Nothing here is about compression progress,
sequences of observations, or control; one observation, finite spaces, natural
logarithms throughout. (5) `H p = 0` is not unfolded to "p is a point mass" in
this file. (6) The in-tree `klDivD` is a raw sum that returns a finite number
off absolute continuity; every use here is on the absolutely continuous side
(posterior against prior, or a joint against the product of its marginals),
where it is the true divergence.
-/

/- PLAIN
Picture a detective with a short list of suspects and a hunch about how likely
each one is. A new clue arrives. If every suspect still on the list would have
left exactly that kind of clue with exactly the same odds, the clue cannot
shift the detective's hunches at all, however odd or noisy the clue looks. A
clue moves the needle only when two suspects still in play would have left
different traces. That is the whole theorem: the average amount by which clues
reshuffle the detective's beliefs is zero precisely when all the live suspects
tell the same story. Two very different cases land in that zero: a detective
who has already narrowed the list to one name, and a pile of clues that has
nothing to do with who did it. The file also keeps the books on a cheat. A
detective who invents one suspect per possible clue ("whoever leaves a red
thread") will be "surprised" by every clue it was not already certain of, on
average as much as any detective looking at the same clues can be, but the
surprise is exactly the cost of writing down which invented suspect it was, so
nothing is gained.
confidence: 78
breaks: the detective's average is taken over clues as the detective's own hunches predict them, not over what the world actually sends, so the picture says nothing about a detective whose suspect list is wrong; and "reshuffling beliefs" here is one specific number (Kullback-Leibler divergence of the new hunches from the old), not any informal sense of surprise or of the paper's compression progress.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <circle cx="10" cy="14" r="3.2" stroke="var(--text2)"/>
  <circle cx="10" cy="30" r="3.2" stroke="var(--text2)"/>
  <line x1="15" y1="14" x2="27" y2="14" stroke="var(--text3)"/>
  <line x1="15" y1="30" x2="27" y2="30" stroke="var(--text3)"/>
  <line x1="32" y1="19" x2="32" y2="12" stroke="var(--text2)"/>
  <line x1="37" y1="19" x2="37" y2="8" stroke="var(--text2)"/>
  <line x1="42" y1="19" x2="42" y2="14" stroke="var(--text2)"/>
  <line x1="32" y1="35" x2="32" y2="28" stroke="var(--text2)"/>
  <line x1="37" y1="35" x2="37" y2="24" stroke="var(--text2)"/>
  <line x1="42" y1="35" x2="42" y2="30" stroke="var(--text2)"/>
  <line x1="52" y1="22" x2="72" y2="22" stroke="var(--text3)" stroke-dasharray="2 2"/>
  <text x="58" y="18" font-size="7" fill="var(--text3)" stroke="none">0</text>
  <circle cx="10" cy="52" r="3.2" stroke="var(--amber)"/>
  <circle cx="10" cy="68" r="3.2" stroke="var(--amber)"/>
  <line x1="15" y1="52" x2="27" y2="52" stroke="var(--text3)"/>
  <line x1="15" y1="68" x2="27" y2="68" stroke="var(--text3)"/>
  <line x1="32" y1="57" x2="32" y2="46" stroke="var(--green)"/>
  <line x1="37" y1="57" x2="37" y2="52" stroke="var(--green)"/>
  <line x1="42" y1="57" x2="42" y2="54" stroke="var(--green)"/>
  <line x1="32" y1="73" x2="32" y2="70" stroke="var(--green)"/>
  <line x1="37" y1="73" x2="37" y2="68" stroke="var(--green)"/>
  <line x1="42" y1="73" x2="42" y2="62" stroke="var(--green)"/>
  <path d="M52 60 L70 60 M65 55 L70 60 L65 65" stroke="var(--green)" stroke-width="2"/>
</svg>
-/

/- REFERENCES
PAPER: Schmidhuber, "Simple Algorithmic Theory of Subjective Beauty, Novelty, Surprise, Interestingness, Attention, Curiosity, Creativity, Art, Science, Music, Jokes", Journal of the Society of Instrument and Control Engineers 48(1):21-32 (2009)
  url: https://doi.org/10.11499/sicejl.48.21
  doi: 10.11499/sicejl.48.21
  "S4.3: 'the relative entropy between its prior and posterior' — compiled on the hypothesis-space reading as `infoGain` / `bayesSurprise`. S3.5: 'two extreme examples of uninteresting, unsurprising, boring data' — one condition on that reading, `boring_iff_live_hypotheses_agree`; a scope condition, not a counter-model."

PAPER: Lindley, "On a Measure of the Information Provided by an Experiment", The Annals of Mathematical Statistics 27(4), 986-1005 (1956)
  url: https://doi.org/10.1214/aoms/1177728069
  doi: 10.1214/aoms/1177728069
  "Definition 2, forms (8) and (10): expected posterior-against-prior information equals the symmetric double sum — `expected_bayesSurprise_eq_mutualInfo` (with the in-tree `mutualInfo_eq_klDivD_prod` for form (10)). Theorem 1: 'I(E) ≥ 0, with equality if, and only if, p(x|θ) does not depend on θ, except possibly in a null set for θ' — `boring_iff_live_hypotheses_agree`. Read through OCR of the scanned PDF; glyph errors possible."

PAPER: Storck, Hochreiter, Schmidhuber, "Reinforcement Driven Information Acquisition in Nondeterministic Environments", Proc. ICANN'95, vol. 2, pages 159-164, EC2 & CIE, Paris (1995)
  url: https://people.idsia.ch/~juergen/icann95new.pdf
  "The 1995 work S4.3 cites (author copy; the venue line is the paper's own footnote). Its Kullback-Leibler variant is between successive estimates of a transition row, not a posterior over a hypothesis class; this module formalises the latter reading. No DOI found; none asserted."

PAPER: Sun, Gomez, Schmidhuber, "Planning to Be Surprised: Optimal Bayesian Exploration in Dynamic Environments", arXiv:1103.5708 (2011)
  url: https://arxiv.org/abs/1103.5708
  "States the expected information gain as the mutual information between hypothesis and observation (there conditioned on history and action), and dates the measuring of learning progress by Kullback-Leibler divergence to the 1950s, citing Lindley and one other work. Read as the arXiv v1 text; venue not checked."
-/

import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.JointDistribution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

/-! # PhysProof.Foundations.InformationTheory.BayesMixture
One-line answer: for a finite prior `w` and likelihood `K`, the evidence-weighted
mean of KL(posterior ‖ prior) is the mutual information of the joint, and it is
zero exactly when all hypotheses of positive prior weight have the same outcome
law (Lindley 1956, Definition 2 and Theorem 1, finite form).
## Main definitions  `mixJoint`, `evidence`, `bayesUpdate`, `infoGain`, `condSnd`,
`bayesSurprise`, `reveal`
## Main results      `bayesSurprise_mixJoint` — the two forms of the reward agree;
`H_mixJoint` — chain rule; `expected_bayesSurprise_eq_mutualInfo`;
`klDivD_eq_zero_iff_of_ac`; `mutualInfo_eq_zero_iff_indep`;
`boring_iff_live_hypotheses_agree`, `interesting_iff_live_hypotheses_disagree`;
`boring_for_every_observer_iff`; `reveal_surprise_minus_model_cost`,
`reveal_prod_hypothesis_info_vs_predictive_surprise`.
## Why this matters  One definition set for the S4.3 reward of Schmidhuber 2009,
so later curiosity-reward modules import it instead of re-declaring it.
## Where it breaks   Textbook, finite, one observation; every expectation is under
the agent's own mixture, so nothing is said about a misspecified world; nothing
here is about compression progress.
Provenance: 2026-10-05, consolidated from the scoping pass in
META/schmidhuber-scope-2026-10-04/ (probes c07, c09 and their skeptic and critic files). -/

namespace PhysProof.InformationTheory.Bayes

open Real Finset
open scoped BigOperators

variable {X Θ : Type*} [Fintype X] [Fintype Θ]

/-! ## Part 1 — the definition set, channel form -/

/-- **Channel joint.** The joint law of (outcome, hypothesis) induced by a prior
    `w` over hypotheses and a likelihood `K`: `P(x, θ) = w(θ) · K_θ(x)`. -/
noncomputable def mixJoint (w : FinDist Θ) (K : Θ → FinDist X) : FinDist (X × Θ) where
  prob := fun p => w.prob p.2 * (K p.2).prob p.1
  nonneg := fun p => mul_nonneg (w.nonneg _) ((K p.2).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    have : ∀ θ ∈ (Finset.univ : Finset Θ),
        ∑ x, w.prob θ * (K θ).prob x = w.prob θ := by
      intro θ _
      rw [← Finset.mul_sum, (K θ).sum_one, mul_one]
    rw [Finset.sum_congr rfl this]
    exact w.sum_one

/-- **Evidence** (marginal likelihood) of outcome `x`: `ξ(x) = ∑_θ w(θ) K_θ(x)`. -/
noncomputable def evidence (w : FinDist Θ) (K : Θ → FinDist X) (x : X) : ℝ :=
  ∑ θ, w.prob θ * (K θ).prob x

/-- **Bayes posterior** after observing `x`: `w(θ) K_θ(x) / ξ(x)`. Needs positive
    evidence; `exists_evidence_pos` shows the hypothesis is satisfiable. -/
noncomputable def bayesUpdate (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : FinDist Θ where
  prob := fun θ => w.prob θ * (K θ).prob x / evidence w K x
  nonneg := fun θ => div_nonneg (mul_nonneg (w.nonneg _) ((K θ).nonneg _)) h.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self h.ne'

/-- **Information gain** of outcome `x`: `D_KL(posterior ‖ prior)`, in nats. This is
    the hypothesis-space reading of the S4.3 reward of Schmidhuber 2009 ("the
    relative entropy between its prior and posterior"). The in-tree `klDivD` is a
    raw sum; here the posterior is absolutely continuous with respect to the prior,
    so the value is the true divergence. `bayesSurprise_mixJoint` identifies this
    with the total joint form `bayesSurprise`. -/
noncomputable def infoGain (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : ℝ :=
  klDivD (bayesUpdate w K x h) w

/-- Bookkeeping: evidence is a sum of nonnegative terms. -/
theorem evidence_nonneg (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    0 ≤ evidence w K x :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (w.nonneg _) ((K θ).nonneg _)

/-- Bookkeeping: evidence is a probability, so at most `1`. -/
theorem evidence_le_one (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    evidence w K x ≤ 1 := by
  calc evidence w K x ≤ ∑ θ, w.prob θ * 1 :=
        Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left ((K θ).prob_le_one x) (w.nonneg θ)
    _ = 1 := by simp only [mul_one]; exact w.sum_one

/-- Bookkeeping: the hypothesis marginal of the channel joint is the prior. -/
@[simp] theorem snd_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) :
    (mixJoint w K).snd = w := by
  refine FinDist.ext fun θ => ?_
  change ∑ x, w.prob θ * (K θ).prob x = w.prob θ
  rw [← Finset.mul_sum, (K θ).sum_one, mul_one]

/-- Definitional (`rfl`): the outcome marginal of the channel joint is the evidence. -/
theorem fst_mixJoint_prob (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    (mixJoint w K).fst.prob x = evidence w K x := rfl

/-- Bookkeeping, non-vacuity of the hypothesis `0 < evidence w K x`: every mixture
    gives positive evidence to at least one outcome. -/
theorem exists_evidence_pos (w : FinDist Θ) (K : Θ → FinDist X) :
    ∃ x, 0 < evidence w K x :=
  (mixJoint w K).fst.exists_pos

/-- Bookkeeping: positive posterior mass forces positive prior mass and positive
    likelihood. In particular the posterior is absolutely continuous with respect to
    the prior. -/
theorem pos_of_bayesUpdate_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (θ : Θ) (hpos : 0 < (bayesUpdate w K x h).prob θ) :
    0 < w.prob θ ∧ 0 < (K θ).prob x := by
  have hpdef : (bayesUpdate w K x h).prob θ = w.prob θ * (K θ).prob x / evidence w K x := rfl
  have hnum : 0 < w.prob θ * (K θ).prob x := by
    by_contra hcon
    have h0 : w.prob θ * (K θ).prob x = 0 :=
      le_antisymm (not_lt.mp hcon) (mul_nonneg (w.nonneg _) ((K θ).nonneg _))
    rw [hpdef, h0, zero_div] at hpos
    exact lt_irrefl _ hpos
  constructor
  · rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul] at hnum; exact absurd hnum (lt_irrefl _)
    · exact hp
  · rcases ((K θ).nonneg x).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero] at hnum; exact absurd hnum (lt_irrefl _)
    · exact hp

/-- Bookkeeping: the posterior still gives the observed outcome positive evidence, so
    a second update on the same outcome is defined. -/
theorem evidence_bayesUpdate_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : 0 < evidence (bayesUpdate w K x h) K x := by
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ (Finset.univ : Finset Θ), 0 < w.prob θ * (K θ).prob x := by
    by_contra hcon
    have hall : ∀ θ ∈ (Finset.univ : Finset Θ), w.prob θ * (K θ).prob x ≤ 0 :=
      fun θ hθ => not_lt.mp fun hlt => hcon ⟨θ, hθ, hlt⟩
    have : evidence w K x ≤ 0 := Finset.sum_nonpos hall
    linarith
  have hK : 0 < (K θ).prob x := by
    rcases ((K θ).nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hθ; exact absurd hθ (lt_irrefl _)
    · exact hpos
  have hterm : 0 < (bayesUpdate w K x h).prob θ * (K θ).prob x :=
    mul_pos (div_pos hθ h) hK
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (f := fun θ' => (bayesUpdate w K x h).prob θ' * (K θ').prob x)
      (fun θ' _ => mul_nonneg ((bayesUpdate w K x h).nonneg _) ((K θ').nonneg _))
      (Finset.mem_univ θ))

/-- Thin: information gain is nonnegative. This is the in-tree Gibbs inequality
    under absolute continuity (`klDivD_nonneg_of_absolutelyContinuous`); the
    posterior vanishes wherever the prior does. -/
theorem infoGain_nonneg (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : 0 ≤ infoGain w K x h := by
  refine klDivD_nonneg_of_absolutelyContinuous _ _ fun θ hθ => ?_
  change w.prob θ * (K θ).prob x / evidence w K x = 0
  rw [hθ, zero_mul, zero_div]

/-- Thin: if the likelihood OF THIS outcome is the same number on the prior's
    support, the posterior is the prior. Only the one outcome `x` and only the
    hypotheses of positive weight matter. -/
theorem bayesUpdate_eq_prior_of_const_on_support (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (c : ℝ) (hc : ∀ θ, 0 < w.prob θ → (K θ).prob x = c) :
    bayesUpdate w K x h = w := by
  have hev : evidence w K x = c := by
    unfold evidence
    have : ∀ θ ∈ (Finset.univ : Finset Θ), w.prob θ * (K θ).prob x = w.prob θ * c := by
      intro θ _
      rcases (w.nonneg θ).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul, zero_mul]
      · rw [hc θ hp]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, w.sum_one, one_mul]
  have hcpos : 0 < c := hev ▸ h
  refine FinDist.ext fun θ => ?_
  change w.prob θ * (K θ).prob x / evidence w K x = w.prob θ
  rw [hev]
  rcases (w.nonneg θ).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul, zero_div]
  · rw [hc θ hp]; exact mul_div_cancel_right₀ _ hcpos.ne'

/-- Thin, special case of `bayesUpdate_eq_prior_of_const_on_support`: a likelihood
    that ignores the hypothesis leaves the prior unchanged. -/
theorem bayesUpdate_const (w : FinDist Θ) (k : FinDist X) (x : X)
    (h : 0 < evidence w (fun _ => k) x) :
    bayesUpdate w (fun _ => k) x h = w :=
  bayesUpdate_eq_prior_of_const_on_support w (fun _ => k) x h (k.prob x) (fun _ _ => rfl)

/-! ## Part 2 — the same objects for an arbitrary joint, and the bridge -/

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Posterior of a joint.** The conditional law of the second coordinate
    (hypothesis) given that the first (outcome) is `a`. Needs positive evidence. -/
noncomputable def condSnd (d : FinDist (α × β)) (a : α) (h : 0 < d.fst.prob a) : FinDist β where
  prob := fun b => d.prob (a, b) / d.fst.prob a
  nonneg := fun b => div_nonneg (d.nonneg _) h.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self h.ne'

/-- **Bayesian surprise** of outcome `a` under a joint `d`: `D_KL(posterior ‖ prior)`
    with prior `d.snd` and posterior `condSnd d a`, in nats. Total by convention: an
    outcome of zero evidence has surprise `0`. The convention is harmless in every
    expectation below because such outcomes carry zero weight. -/
noncomputable def bayesSurprise (d : FinDist (α × β)) (a : α) : ℝ :=
  if h : 0 < d.fst.prob a then klDivD (condSnd d a h) d.snd else 0

/-- Thin: Bayesian surprise is nonnegative (Gibbs under absolute continuity; the
    posterior of a joint vanishes wherever its second marginal does). -/
theorem bayesSurprise_nonneg (d : FinDist (α × β)) (a : α) : 0 ≤ bayesSurprise d a := by
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    refine klDivD_nonneg_of_absolutelyContinuous _ _ fun b hb => ?_
    have hab : d.prob (a, b) = 0 := le_antisymm (hb ▸ d.prob_le_snd a b) (d.nonneg _)
    change d.prob (a, b) / d.fst.prob a = 0
    rw [hab, zero_div]
  · rw [dif_neg h]

end Joint

/-- Definitional (`rfl` after extensionality): the joint-form posterior of the
    channel joint is the channel-form posterior. -/
theorem condSnd_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    condSnd (mixJoint w K) x ((fst_mixJoint_prob w K x).symm ▸ h) = bayesUpdate w K x h := by
  refine FinDist.ext fun θ => ?_
  rfl

/-- Bookkeeping: **the two forms of the S4.3 reward are one definition.** On the
    channel joint, at an outcome of positive evidence, `bayesSurprise` is `infoGain`.
    Every theorem stated for one form transfers to the other. -/
theorem bayesSurprise_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    bayesSurprise (mixJoint w K) x = infoGain w K x h := by
  have hpos : 0 < (mixJoint w K).fst.prob x := (fst_mixJoint_prob w K x).symm ▸ h
  unfold bayesSurprise infoGain
  rw [dif_pos hpos, snd_mixJoint]
  exact congrArg (fun q => klDivD q w) (condSnd_mixJoint w K x h)

/-- Definitional: at zero evidence the joint form is `0` by its convention (the
    channel form is not defined there). -/
theorem bayesSurprise_mixJoint_of_not_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : ¬ 0 < evidence w K x) : bayesSurprise (mixJoint w K) x = 0 := by
  unfold bayesSurprise
  rw [dif_neg (by rw [fst_mixJoint_prob]; exact h)]

/-! ## Part 3 — chain rule and the expectation identities -/

/-- Thin, textbook: **entropy chain rule for a channel joint**,
    `H(X, Θ) = H(Θ) + ∑_θ w(θ) H(K_θ)`, via `Real.negMulLog_mul`. No support
    hypothesis. -/
theorem H_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) :
    H (mixJoint w K) = H w + ∑ θ, w.prob θ * H (K θ) := by
  unfold H
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ θ ∈ (Finset.univ : Finset Θ),
      ∑ x, Real.negMulLog ((mixJoint w K).prob (x, θ))
        = Real.negMulLog (w.prob θ)
          + w.prob θ * ∑ x, Real.negMulLog ((K θ).prob x) := by
    intro θ _
    have hterm : ∀ x ∈ (Finset.univ : Finset X),
        Real.negMulLog ((mixJoint w K).prob (x, θ))
          = (K θ).prob x * Real.negMulLog (w.prob θ)
            + w.prob θ * Real.negMulLog ((K θ).prob x) :=
      fun x _ => Real.negMulLog_mul (w.prob θ) ((K θ).prob x)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      (K θ).sum_one, one_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]

/-- Definitional: `H(X) = I(X;Θ) + ∑_θ w(θ) H(K_θ)` for a channel joint. Because
    `mutualInfo` is DEFINED in tree as `H fst + H snd - H joint`, this is that
    definition plus `H_mixJoint` and `ring`. The sum on the right is the conditional
    entropy `H(X|Θ)` of the channel joint (no `condEntropy` definition exists in
    tree; the name is descriptive). The statement mentions neither surprisal nor
    information gain; the literal form is
    `expected_infoContent_eq_expected_bayesSurprise_add_condEntropy`. -/
theorem H_fst_mixJoint_eq_mutualInfo_add_condEntropy (w : FinDist Θ) (K : Θ → FinDist X) :
    H (mixJoint w K).fst = mutualInfo (mixJoint w K) + ∑ θ, w.prob θ * H (K θ) := by
  unfold mutualInfo
  rw [snd_mixJoint, H_mixJoint]
  ring

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Expected Bayesian surprise is mutual information** (textbook: Lindley 1956,
    Definition 2, forms (8) and (10)). For any finite joint, the evidence-weighted
    mean of `D_KL(posterior ‖ prior)` equals `mutualInfo d`. No support hypothesis:
    zero-evidence rows contribute zero on both sides. The expectation is under the
    joint's own outcome marginal. -/
theorem expected_bayesSurprise_eq_mutualInfo (d : FinDist (α × β)) :
    ∑ a, d.fst.prob a * bayesSurprise d a = mutualInfo d := by
  rw [mutualInfo_eq_klDivD_prod]
  unfold klDivD
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    unfold klDivD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change d.fst.prob a * (d.prob (a, b) / d.fst.prob a
        * Real.log (d.prob (a, b) / d.fst.prob a / d.snd.prob b))
      = d.prob (a, b) * Real.log (d.prob (a, b) / (d.fst.prob a * d.snd.prob b))
    rw [div_div, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  · rw [dif_neg h]
    have h0 : d.fst.prob a = 0 := le_antisymm (not_lt.mp h) (d.fst.nonneg a)
    rw [mul_zero]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb : d.prob (a, b) = 0 := le_antisymm (h0 ▸ d.prob_le_fst a b) (d.nonneg _)
    rw [hb, zero_mul]

end Joint

/-- Bookkeeping: the channel form of `expected_bayesSurprise_eq_mutualInfo`. The
    evidence-weighted mean of the pointwise `infoGain` (taken as `0` where the
    evidence is zero and `infoGain` is undefined) is the mutual information of the
    channel joint. The expectation is under the agent's own mixture. -/
theorem expected_infoGain_eq_mutualInfo (w : FinDist Θ) (K : Θ → FinDist X) :
    ∑ x, evidence w K x * (if h : 0 < evidence w K x then infoGain w K x h else 0)
      = mutualInfo (mixJoint w K) := by
  rw [← expected_bayesSurprise_eq_mutualInfo]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fst_mixJoint_prob]
  by_cases h : 0 < evidence w K x
  · rw [dif_pos h, bayesSurprise_mixJoint w K x h]
  · rw [dif_neg h, bayesSurprise_mixJoint_of_not_pos w K x h]

/-- Bookkeeping: the literal form of `H_fst_mixJoint_eq_mutualInfo_add_condEntropy`.
    Mean surprisal of the outcome (in-tree `infoContent` under the evidence) equals
    mean Bayesian surprise plus the prior-weighted entropy of the likelihoods. It is
    the in-tree `H_eq_expected_surprisal`, `expected_bayesSurprise_eq_mutualInfo`
    and the chain rule put together; textbook `H(X) = I(X;Θ) + H(X|Θ)`. Both
    expectations are under the agent's own mixture. -/
theorem expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
    (w : FinDist Θ) (K : Θ → FinDist X) :
    ∑ x, evidence w K x * infoContent (mixJoint w K).fst x
      = ∑ x, evidence w K x * bayesSurprise (mixJoint w K) x
        + ∑ θ, w.prob θ * H (K θ) := by
  have h1 : ∑ x, evidence w K x * infoContent (mixJoint w K).fst x = H (mixJoint w K).fst :=
    (H_eq_expected_surprisal (mixJoint w K).fst).symm
  have h2 : ∑ x, evidence w K x * bayesSurprise (mixJoint w K) x = mutualInfo (mixJoint w K) :=
    expected_bayesSurprise_eq_mutualInfo (mixJoint w K)
  rw [h1, h2, H_fst_mixJoint_eq_mutualInfo_add_condEntropy]

/-! ## Part 4 — the zero set: equality in Gibbs, pointwise and global -/

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Equality case of Gibbs under absolute continuity** (textbook). If `q` vanishes
    only where `p` does, then `D_KL(p‖q) = 0` iff `p = q`. This is a general fact
    about `FinDist` that mentions no prior, likelihood or posterior; it sits in
    namespace `Bayes` only because this module keeps one namespace. It generalises
    the in-tree `klDivD_eq_zero_iff`, whose hypothesis is full support of `q`. A
    prior with a ruled-out hypothesis does not have full support, so this is the
    form a posterior-against-prior statement needs. -/
theorem klDivD_eq_zero_iff_of_ac (p q : FinDist α)
    (hac : ∀ i, q.prob i = 0 → p.prob i = 0) : klDivD p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hnn : ∀ i ∈ (Finset.univ : Finset α),
        0 ≤ p.prob i * Real.log (p.prob i / q.prob i) - (p.prob i - q.prob i) := by
      intro i _
      rcases (q.nonneg i).eq_or_lt with hqi | hqi
      · rw [← hqi, hac i hqi.symm]; simp only [zero_mul, sub_self, le_refl]
      · exact sub_nonneg.mpr (sub_le_mul_log_div (p.nonneg i) hqi)
    have hslack : ∑ i, (p.prob i * Real.log (p.prob i / q.prob i)
        - (p.prob i - q.prob i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i, (p.prob i - q.prob i) = 0 := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
      have h2 : ∑ i, p.prob i * Real.log (p.prob i / q.prob i) = 0 := h0
      rw [h1, h2, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hslack
    refine FinDist.ext fun i => ?_
    have hi := hall i (Finset.mem_univ i)
    rcases (q.nonneg i).eq_or_lt with hqi | hqi
    · rw [← hqi, hac i hqi.symm]
    · have hiq : p.prob i * Real.log (p.prob i / q.prob i) = p.prob i - q.prob i := by
        linarith [hi]
      rcases (p.nonneg i).eq_or_lt with hpi | hpi
      · exfalso
        rw [← hpi] at hiq
        simp only [zero_mul, zero_sub] at hiq
        linarith
      · by_contra hne
        exact absurd hiq (ne_of_gt (by linarith [sub_lt_mul_log_div hpi hqi hne]))
  · rintro rfl
    exact klDivD_self p

/-- **Pointwise zero set.** Outcome `a` has zero Bayesian surprise iff row `a` of the
    joint is the product of the marginals. No positivity hypothesis: on a
    zero-evidence row both sides hold, by the convention of `bayesSurprise` on the
    left and because the row is identically zero on the right. -/
theorem bayesSurprise_eq_zero_iff (d : FinDist (α × β)) (a : α) :
    bayesSurprise d a = 0 ↔ ∀ b, d.prob (a, b) = d.fst.prob a * d.snd.prob b := by
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    have hac : ∀ b, d.snd.prob b = 0 → (condSnd d a h).prob b = 0 := by
      intro b hb
      have hab : d.prob (a, b) = 0 := le_antisymm (hb ▸ d.prob_le_snd a b) (d.nonneg _)
      change d.prob (a, b) / d.fst.prob a = 0
      rw [hab, zero_div]
    rw [klDivD_eq_zero_iff_of_ac _ _ hac]
    constructor
    · intro heq b
      have hb := congrArg (fun q => q.prob b) heq
      change d.prob (a, b) / d.fst.prob a = d.snd.prob b at hb
      rw [div_eq_iff h.ne'] at hb
      rw [hb]; ring
    · intro hrow
      refine FinDist.ext fun b => ?_
      change d.prob (a, b) / d.fst.prob a = d.snd.prob b
      rw [div_eq_iff h.ne', hrow b]; ring
  · rw [dif_neg h]
    have h0 : d.fst.prob a = 0 := le_antisymm (not_lt.mp h) (d.fst.nonneg a)
    refine ⟨fun _ b => ?_, fun _ => rfl⟩
    have hb : d.prob (a, b) = 0 := le_antisymm (h0 ▸ d.prob_le_fst a b) (d.nonneg _)
    rw [hb, h0, zero_mul]

/-- Thin: every outcome has zero Bayesian surprise iff the mutual information is
    zero. This is "a sum of nonnegative terms is zero iff each term is" applied to
    `expected_bayesSurprise_eq_mutualInfo`, with zero-evidence rows covered by the
    convention of `bayesSurprise`. Only the learner's joint appears; no data source
    is mentioned. -/
theorem bayesSurprise_all_zero_iff_mutualInfo_zero (d : FinDist (α × β)) :
    (∀ a, bayesSurprise d a = 0) ↔ mutualInfo d = 0 := by
  rw [← expected_bayesSurprise_eq_mutualInfo]
  constructor
  · intro h
    exact Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]
  · intro h a
    have hterm : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ d.fst.prob a * bayesSurprise d a :=
      fun a _ => mul_nonneg (d.fst.nonneg a) (bayesSurprise_nonneg d a)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h a (Finset.mem_univ a)
    by_cases hpa : 0 < d.fst.prob a
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hpa.ne'
      · exact h1
    · unfold bayesSurprise; rw [dif_neg hpa]

/-- Thin: every outcome has zero Bayesian surprise iff the joint is the product of
    its marginals (`bayesSurprise_eq_zero_iff` row by row). -/
theorem bayesSurprise_all_zero_iff_indep (d : FinDist (α × β)) :
    (∀ a, bayesSurprise d a = 0) ↔ d = d.fst.prod d.snd := by
  constructor
  · intro h
    refine FinDist.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    rw [FinDist.prod_prob]
    exact (bayesSurprise_eq_zero_iff d a).mp (h a) b
  · intro h a
    rw [bayesSurprise_eq_zero_iff]
    intro b
    have hb : d.prob (a, b) = (d.fst.prod d.snd).prob (a, b) :=
      congrArg (fun q => q.prob (a, b)) h
    rwa [FinDist.prod_prob] at hb

/-- **Mutual information is zero iff the joint is independent** (textbook). No
    support hypothesis. This is a general fact about joint `FinDist`s, with no
    Bayesian content in the statement; it sits in namespace `Bayes` only because this
    module keeps one namespace. The `→` direction is the equality case of Gibbs
    (`klDivD_eq_zero_iff_of_ac`, row by row). The `←` direction is the statement of
    the in-tree `mutualInfo_prod`; the proof here does not call that lemma, both
    directions go through the row-wise zero set `bayesSurprise_eq_zero_iff`. -/
theorem mutualInfo_eq_zero_iff_indep (d : FinDist (α × β)) :
    mutualInfo d = 0 ↔ d = d.fst.prod d.snd :=
  (bayesSurprise_all_zero_iff_mutualInfo_zero d).symm.trans (bayesSurprise_all_zero_iff_indep d)

end Joint

/-- Thin corollary of `bayesSurprise_eq_zero_iff` (**pointwise zero set, channel
    form**): the information gain of outcome `x` is zero iff every hypothesis of
    positive prior weight gives `x` the same likelihood as the mixture does.
    Constancy at the ONE outcome `x` suffices, so a likelihood may depend on the
    hypothesis and still have zero gain at a particular outcome; the global statement
    is `boring_iff_live_hypotheses_agree`. Not in the scoping probes (the c07 skeptic
    listed this converse as uncompiled); assembled here from kernel-checked pieces. -/
theorem infoGain_eq_zero_iff (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    infoGain w K x h = 0 ↔ ∀ θ, 0 < w.prob θ → (K θ).prob x = evidence w K x := by
  rw [← bayesSurprise_mixJoint w K x h, bayesSurprise_eq_zero_iff]
  constructor
  · intro hrow θ hθ
    have h1 := hrow θ
    rw [snd_mixJoint] at h1
    have h2 : w.prob θ * (K θ).prob x = evidence w K x * w.prob θ := h1
    have h3 : w.prob θ * (K θ).prob x = w.prob θ * evidence w K x := by rw [h2]; ring
    exact mul_left_cancel₀ hθ.ne' h3
  · intro hc θ
    rw [snd_mixJoint]
    change w.prob θ * (K θ).prob x = evidence w K x * w.prob θ
    rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0]; ring
    · rw [hc θ hp]; ring

/-! ## Part 5 — Lindley's Theorem 1 in finite form: boring iff the live hypotheses agree -/

/-- **Boring iff the live hypotheses agree** (textbook: Lindley 1956, Theorem 1,
    finite form). The expected Bayesian reward of a channel, `mutualInfo (mixJoint w K)`,
    is zero iff all hypotheses of positive prior weight have the same outcome law.
    On the S4.3 reading of Schmidhuber 2009 this one condition covers both of
    S3.5's "two extreme examples": one live hypothesis
    (`mutualInfo_mixJoint_of_one_live`) and a law that ignores the hypothesis
    (`mutualInfo_mixJoint_const`). A scope condition on that reading; the
    expectation is under the agent's own mixture, for one observation. In the name,
    "boring" abbreviates "zero expected Bayesian reward"; it is not the paper's
    compression-progress notion of boring, which this file does not formalise. -/
theorem boring_iff_live_hypotheses_agree (w : FinDist Θ) (K : Θ → FinDist X) :
    mutualInfo (mixJoint w K) = 0 ↔
      ∀ θ θ', 0 < w.prob θ → 0 < w.prob θ' → K θ = K θ' := by
  rw [mutualInfo_eq_zero_iff_indep]
  constructor
  · intro h θ θ' hθ hθ'
    have key : ∀ η : Θ, 0 < w.prob η → ∀ x, (K η).prob x = (mixJoint w K).fst.prob x := by
      intro η hη x
      have hx := congrArg (fun q => q.prob (x, η)) h
      simp only [FinDist.prod_prob] at hx
      rw [snd_mixJoint] at hx
      have hx' : w.prob η * (K η).prob x = (mixJoint w K).fst.prob x * w.prob η := hx
      have hx'' : w.prob η * (K η).prob x = w.prob η * (mixJoint w K).fst.prob x := by
        rw [hx']; ring
      exact mul_left_cancel₀ hη.ne' hx''
    exact FinDist.ext fun x => by rw [key θ hθ x, key θ' hθ' x]
  · intro h
    obtain ⟨θ₀, hθ₀⟩ := w.exists_pos
    have hK : ∀ θ, 0 < w.prob θ → K θ = K θ₀ := fun θ hθ => h θ θ₀ hθ hθ₀
    have hev : ∀ x, (mixJoint w K).fst.prob x = (K θ₀).prob x := by
      intro x
      rw [fst_mixJoint_prob]
      unfold evidence
      have hterm : ∀ θ ∈ (Finset.univ : Finset Θ),
          w.prob θ * (K θ).prob x = w.prob θ * (K θ₀).prob x := by
        intro θ _
        rcases (w.nonneg θ).eq_or_lt with h0 | hp
        · rw [← h0, zero_mul, zero_mul]
        · rw [hK θ hp]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, w.sum_one, one_mul]
    refine FinDist.ext fun p => ?_
    obtain ⟨x, θ⟩ := p
    rw [FinDist.prod_prob, snd_mixJoint, hev x]
    change w.prob θ * (K θ).prob x = (K θ₀).prob x * w.prob θ
    rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0]; ring
    · rw [hK θ hp]; ring

/-- Thin: **interesting iff two live hypotheses disagree**, the positive half of
    `boring_iff_live_hypotheses_agree` (its contrapositive plus `mutualInfo_nonneg`).
    The expected Bayesian reward is strictly positive iff two hypotheses of positive
    prior weight have different outcome laws. -/
theorem interesting_iff_live_hypotheses_disagree (w : FinDist Θ) (K : Θ → FinDist X) :
    0 < mutualInfo (mixJoint w K) ↔
      ∃ θ θ', 0 < w.prob θ ∧ 0 < w.prob θ' ∧ K θ ≠ K θ' := by
  have hnn := mutualInfo_nonneg (mixJoint w K)
  constructor
  · intro hpos
    by_contra hcon
    have hall : ∀ θ θ', 0 < w.prob θ → 0 < w.prob θ' → K θ = K θ' := by
      intro θ θ' hθ hθ'
      by_contra hne
      exact hcon ⟨θ, θ', hθ, hθ', hne⟩
    have := (boring_iff_live_hypotheses_agree w K).mpr hall
    linarith
  · rintro ⟨θ, θ', hθ, hθ', hne⟩
    rcases hnn.eq_or_lt with h0 | hpos
    · exact absurd ((boring_iff_live_hypotheses_agree w K).mp h0.symm θ θ' hθ hθ') hne
    · exact hpos

/-- Thin corollary (one instance of the live hypotheses agreeing): a likelihood that
    ignores the hypothesis has zero expected Bayesian reward under every prior. The
    Bayesian reading of the white-noise extreme of S3.5; the statement says
    "hypothesis-independent law", not "uniform", and `k` may be any law. -/
theorem mutualInfo_mixJoint_const (w : FinDist Θ) (k : FinDist X) :
    mutualInfo (mixJoint w (fun _ => k)) = 0 :=
  (boring_iff_live_hypotheses_agree w (fun _ => k)).mpr (fun _ _ _ _ => rfl)

/-- Thin corollary (another instance): a prior with a single live hypothesis has zero
    expected Bayesian reward on every channel, noisy or not. This module's Bayesian
    reading of the dark-room extreme of S3.5 (a learner with nothing left to
    distinguish); it is a statement about the prior, not about a compressor, and
    the paper's own wording is about compression progress. -/
theorem mutualInfo_mixJoint_of_one_live (w : FinDist Θ) (K : Θ → FinDist X) (θ₀ : Θ)
    (hone : ∀ θ, 0 < w.prob θ → θ = θ₀) : mutualInfo (mixJoint w K) = 0 :=
  (boring_iff_live_hypotheses_agree w K).mpr
    (fun θ θ' hθ hθ' => by rw [hone θ hθ, hone θ' hθ'])

/-! ## Part 6 — the reveal observer, observer dependence, and the model-cost accounting -/

section Reveal

/-- **The reveal observer.** Hypothesis `θ ~ p`, outcome `x = θ`: one point-mass
    hypothesis per outcome. Its outcome marginal is `p` (`fst_reveal`), but in its own
    model the outcome is a deterministic readout of the hypothesis, so it shares
    with other observers of `p` the MARGINAL law only. -/
noncomputable def reveal [DecidableEq X] (p : FinDist X) : FinDist (X × X) :=
  mixJoint p (fun θ => dirac θ)

/-- Bookkeeping: the reveal joint lives on the diagonal. -/
theorem reveal_prob [DecidableEq X] (p : FinDist X) (x θ : X) :
    (reveal p).prob (x, θ) = if x = θ then p.prob θ else 0 := by
  change p.prob θ * (dirac θ).prob x = _
  rw [dirac_prob]
  by_cases h : x = θ
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- Bookkeeping: the outcome marginal of the reveal observer is `p`. -/
theorem fst_reveal [DecidableEq X] (p : FinDist X) : (reveal p).fst = p := by
  refine FinDist.ext fun x => ?_
  change ∑ θ, p.prob θ * (dirac θ).prob x = p.prob x
  rw [Finset.sum_eq_single x]
  · rw [dirac_prob, if_pos rfl, mul_one]
  · intro θ _ hθ
    rw [dirac_prob, if_neg (Ne.symm hθ), mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Bookkeeping: the prior of the reveal observer is `p`. -/
theorem snd_reveal [DecidableEq X] (p : FinDist X) : (reveal p).snd = p := snd_mixJoint _ _

/-- Textbook, small: `I(X;X) = H(X)`. The reveal observer's mutual information is the
    whole entropy of the outcome law, by the chain rule with zero conditional
    entropy. -/
theorem mutualInfo_reveal [DecidableEq X] (p : FinDist X) : mutualInfo (reveal p) = H p := by
  have h := H_fst_mixJoint_eq_mutualInfo_add_condEntropy p (fun θ => dirac θ)
  have hz : ∑ θ, p.prob θ * H (dirac θ) = 0 :=
    Finset.sum_eq_zero fun θ _ => by rw [H_dirac, mul_zero]
  have hf : (mixJoint p (fun θ => dirac θ)).fst = p := fst_reveal p
  rw [hz, add_zero, hf] at h
  exact h.symm

/-- Thin: the `←` half of `boring_for_every_observer_iff` over an arbitrary
    hypothesis space. If `H p = 0`, every joint with outcome marginal `p` has zero
    mutual information (in-tree `mutualInfo_le_H_left` and `mutualInfo_nonneg`). -/
theorem boring_for_every_observer_of_H_zero (p : FinDist X) (h : H p = 0)
    (d : FinDist (X × Θ)) (hd : d.fst = p) : mutualInfo d = 0 := by
  have h1 := mutualInfo_le_H_left d
  rw [hd, h] at h1
  exact le_antisymm h1 (mutualInfo_nonneg d)

/-- Small, two in-file lemmas (`mutualInfo_reveal` and
    `boring_for_every_observer_of_H_zero`): **boredom is observer-independent iff
    `H p = 0`.** An outcome law `p` on `X` has
    zero mutual information under EVERY joint on `X × X` with outcome marginal `p` iff
    its entropy is zero. The quantifier ranges over hypothesis spaces of the same type
    `X`, which is enough to host the reveal observer; the `←` half over an arbitrary
    hypothesis type is `boring_for_every_observer_of_H_zero`. For any other law,
    uniform or not, the reveal observer has expected reward `H p > 0`
    (`mutualInfo_reveal`, in-tree `H_nonneg`) while the product observer has `0`
    (in-tree `mutualInfo_prod`); what the reveal observer's reward is worth is the
    subject of `reveal_surprise_minus_model_cost` and
    `reveal_prod_hypothesis_info_vs_predictive_surprise`. The observers quantified
    over share only the marginal law `p`. `H p = 0` is not unfolded to "point mass"
    here, so the headline says "iff `H p = 0`", not "iff deterministic". As in
    `boring_iff_live_hypotheses_agree`, "boring" in the name abbreviates "zero expected
    Bayesian reward" and an "observer" is a joint law with outcome marginal `p`. -/
theorem boring_for_every_observer_iff (p : FinDist X) :
    (∀ d : FinDist (X × X), d.fst = p → mutualInfo d = 0) ↔ H p = 0 := by
  classical
  constructor
  · intro h
    have h1 := h (reveal p) (fst_reveal p)
    rwa [mutualInfo_reveal] at h1
  · intro h d hd
    exact boring_for_every_observer_of_H_zero p h d hd

variable [DecidableEq X]

/-- Thin (a small computation): the reveal observer's Bayesian surprise at outcome `x`
    is the full surprisal `-log p(x)` (in-tree `infoContent`); its posterior is the
    point mass at `x`. -/
theorem bayesSurprise_reveal (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x = infoContent p x := by
  change bayesSurprise (reveal p) x = - Real.log (p.prob x)
  have hpos : 0 < (reveal p).fst.prob x := by rw [fst_reveal]; exact hx
  unfold bayesSurprise
  rw [dif_pos hpos]
  have hpost : condSnd (reveal p) x hpos = dirac x := by
    refine FinDist.ext fun θ => ?_
    change (reveal p).prob (x, θ) / (reveal p).fst.prob x = (dirac x).prob θ
    rw [reveal_prob, fst_reveal, dirac_prob]
    by_cases h : x = θ
    · subst h; rw [if_pos rfl, if_pos rfl, div_self hx.ne']
    · have h' : ¬ θ = x := fun e => h e.symm
      rw [if_neg h, if_neg h', zero_div]
  rw [hpost, snd_reveal]
  unfold klDivD
  rw [Finset.sum_eq_single x]
  · rw [dirac_prob, if_pos rfl, one_mul, one_div, Real.log_inv]
  · intro b _ hb; rw [dirac_prob, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Bookkeeping: the reveal observer's surprise at `x` IS the cost of naming the
    hypothesis `θ = x` under its own prior (`bayesSurprise_reveal` with
    `snd_reveal`). -/
theorem bayesSurprise_reveal_eq_model_cost (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x = infoContent (reveal p).snd x := by
  rw [bayesSurprise_reveal p x hx, snd_reveal]

/-- Bookkeeping: two-part code length for the reveal observer. The code length of `x`
    under the evidence equals (cost of naming the hypothesis `x`) plus (cost of `x`
    given that hypothesis), and the second term is `-log 1 = 0`. -/
theorem reveal_two_part_code_length (p : FinDist X) (x : X) :
    infoContent (reveal p).fst x
      = infoContent (reveal p).snd x + infoContent (dirac x) x := by
  rw [fst_reveal, snd_reveal]
  have h1 : infoContent (dirac x) x = 0 := by
    unfold infoContent
    rw [dirac_prob, if_pos rfl, Real.log_one, neg_zero]
  rw [h1, add_zero]

/-- Bookkeeping: **surprise minus model cost is zero** for the reveal observer, at
    every outcome of positive probability. A restatement of
    `bayesSurprise_reveal_eq_model_cost`: once naming the hypothesis is charged, the
    observer that memorises outcomes as hypotheses has no net saving. -/
theorem reveal_surprise_minus_model_cost (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x - infoContent (reveal p).snd x = 0 := by
  rw [bayesSurprise_reveal_eq_model_cost p x hx]; ring

end Reveal

/-! ### The predictive reading of "before and after"

S4.3 speaks of "the learning predictor's subjective probability distributions before
and after new observations". If those are the PREDICTIVE laws for the next outcome
rather than the posterior over hypotheses, the change on seeing `x₁` is
`D_KL(P(x₂ | x₁) ‖ P(x₂))`, which is `bayesSurprise` of the observer's law on the pair
`(x₁, x₂)` and depends on nothing else. -/

section Predictive
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Thin: for an independent pair every outcome has zero Bayesian surprise (the
    posterior is the prior). -/
theorem bayesSurprise_prod (p : FinDist α) (q : FinDist β) (a : α) :
    bayesSurprise (p.prod q) a = 0 := by
  rw [bayesSurprise_eq_zero_iff]
  intro b
  rw [FinDist.fst_prod, FinDist.snd_prod, FinDist.prod_prob]

/-- Thin, one rewrite from `bayesSurprise_prod` (**predictive reading**): any observer,
    with any hypothesis space `Θ` and any joint, whose law on the pair `(x₁, x₂)` is a
    product has zero predictive surprise at every first outcome. The hypothesis `hD`
    does all the work: the observer `D` and its hypothesis space enter the conclusion
    only through the pair marginal `D.fst`, which is the point of the predictive
    reading and also why this adds nothing to `bayesSurprise_prod`. -/
theorem predictive_surprise_zero_of_product_law (p : FinDist α) (q : FinDist β)
    (D : FinDist ((α × β) × Θ)) (hD : D.fst = p.prod q) (x₁ : α) :
    bayesSurprise D.fst x₁ = 0 := by
  rw [hD]; exact bayesSurprise_prod p q x₁

/-- Thin (**one observer, two readings**): the reveal observer of a product law
    `p ⊗ q` has hypothesis-space information `H p + H q` (the most any observer of
    that law can have, by the in-tree `mutualInfo_le_H_left` and `H_prod`) and
    predictive surprise exactly zero at every first outcome. So the reveal observer's
    positive reward appears on the hypothesis-space reading of S4.3 and not on the
    predictive one. A conjunction of `mutualInfo_reveal` with the in-tree `H_prod`,
    and of `fst_reveal` with `bayesSurprise_prod`. -/
theorem reveal_prod_hypothesis_info_vs_predictive_surprise [DecidableEq α] [DecidableEq β]
    (p : FinDist α) (q : FinDist β) :
    mutualInfo (reveal (p.prod q)) = H p + H q ∧
      ∀ x₁, bayesSurprise (reveal (p.prod q)).fst x₁ = 0 := by
  refine ⟨?_, fun x₁ => ?_⟩
  · rw [mutualInfo_reveal, H_prod]
  · rw [fst_reveal]; exact bayesSurprise_prod p q x₁

end Predictive

/-! ## Inline tests (CLAUDE.md principle 6) -/

#check (bayesSurprise_mixJoint)
#check (H_mixJoint)
#check (expected_bayesSurprise_eq_mutualInfo)
#check (klDivD_eq_zero_iff_of_ac)
#check (mutualInfo_eq_zero_iff_indep)
#check (boring_iff_live_hypotheses_agree)
#check (interesting_iff_live_hypotheses_disagree)
#check (boring_for_every_observer_iff)
#check (reveal_surprise_minus_model_cost)

/-- Concrete instance: a learner whose two hypotheses about a coin are "always
    false" and "always true", each with prior weight 1/2, has strictly positive
    expected Bayesian reward. -/
example : 0 < mutualInfo (mixJoint (uniformDist Bool) (fun b => dirac b)) := by
  refine (interesting_iff_live_hypotheses_disagree _ _).mpr ⟨false, true, ?_, ?_, ?_⟩
  · unfold uniformDist; positivity
  · unfold uniformDist; positivity
  · intro h
    have h1 := congrArg (fun q => q.prob true) h
    simp [dirac_prob] at h1

/-- Concrete instance: the same learner in front of a fair coin that ignores the
    hypothesis has zero expected Bayesian reward, and so does a learner with a single
    hypothesis in front of any channel. -/
example : mutualInfo (mixJoint (uniformDist Bool) (fun _ => fairCoin)) = 0 :=
  mutualInfo_mixJoint_const _ _
example (K : Unit → FinDist Bool) (w : FinDist Unit) : mutualInfo (mixJoint w K) = 0 :=
  mutualInfo_mixJoint_of_one_live w K () (fun _ _ => rfl)

/-- Concrete instance (control): the guard `0 < w.prob θ` in
    `boring_iff_live_hypotheses_agree` is load-bearing. With all prior weight on one
    hypothesis the expected reward is zero although the two likelihoods differ, so
    the iff with the guard removed would be false. -/
example : mutualInfo (mixJoint (dirac true) (fun b : Bool => dirac b)) = 0
    ∧ (dirac false : FinDist Bool) ≠ dirac true := by
  refine ⟨mutualInfo_mixJoint_of_one_live _ _ true fun θ hθ => ?_, fun h => ?_⟩
  · by_contra hne
    rw [dirac_prob, if_neg hne] at hθ
    exact lt_irrefl _ hθ
  · have h1 := congrArg (fun q => q.prob true) h
    simp [dirac_prob] at h1

/-- Concrete instance: the expectation identity is not `0 = 0` in general. For the
    reveal observer of a fair coin both sides are `log 2`. -/
example :
    ∑ a, (reveal (uniformDist Bool)).fst.prob a * bayesSurprise (reveal (uniformDist Bool)) a
      = Real.log 2 := by
  rw [expected_bayesSurprise_eq_mutualInfo, mutualInfo_reveal, H_uniform_eq_log_card,
    Fintype.card_bool, Nat.cast_ofNat]

/-- Concrete instance: a constant outcome is boring for every observer. -/
example (d : FinDist (Bool × Bool)) (hd : d.fst = dirac true) : mutualInfo d = 0 :=
  (boring_for_every_observer_iff (dirac true)).mpr (H_dirac true) d hd

/-- Concrete instance (control): a fair coin is NOT boring for every observer; the
    reveal observer has expected reward `log 2`. -/
example : mutualInfo (reveal (uniformDist Bool)) = Real.log 2 := by
  rw [mutualInfo_reveal, H_uniform_eq_log_card, Fintype.card_bool]; norm_num
example : ¬ (∀ d : FinDist (Bool × Bool), d.fst = uniformDist Bool → mutualInfo d = 0) := by
  intro h
  have h1 := (boring_for_every_observer_iff (uniformDist Bool)).mp h
  rw [H_uniform_eq_log_card, Fintype.card_bool] at h1
  have : (0 : ℝ) < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  linarith

/-- Concrete instance: the reveal observer of two independent fair coins has
    hypothesis-space information `2 log 2` and predictive surprise zero. -/
example :
    mutualInfo (reveal ((uniformDist Bool).prod (uniformDist Bool))) = 2 * Real.log 2 ∧
      ∀ x₁, bayesSurprise (reveal ((uniformDist Bool).prod (uniformDist Bool))).fst x₁ = 0 := by
  obtain ⟨h1, h2⟩ := reveal_prod_hypothesis_info_vs_predictive_surprise
    (uniformDist Bool) (uniformDist Bool)
  refine ⟨?_, h2⟩
  rw [h1, H_uniform_eq_log_card, Fintype.card_bool, Nat.cast_ofNat]; ring

end PhysProof.InformationTheory.Bayes

-- ============================================================
-- Sorry regression guards + pure-kernel honesty guards
namespace PhysProof.InformationTheory.Bayes
assert_no_sorry evidence_nonneg
assert_no_sorry evidence_le_one
assert_no_sorry snd_mixJoint
assert_no_sorry fst_mixJoint_prob
assert_no_sorry exists_evidence_pos
assert_no_sorry pos_of_bayesUpdate_pos
assert_no_sorry evidence_bayesUpdate_pos
assert_no_sorry infoGain_nonneg
assert_no_sorry bayesUpdate_eq_prior_of_const_on_support
assert_no_sorry bayesUpdate_const
assert_no_sorry bayesSurprise_nonneg
assert_no_sorry condSnd_mixJoint
assert_no_sorry bayesSurprise_mixJoint
assert_no_sorry bayesSurprise_mixJoint_of_not_pos
assert_no_sorry H_mixJoint
assert_no_sorry H_fst_mixJoint_eq_mutualInfo_add_condEntropy
assert_no_sorry expected_bayesSurprise_eq_mutualInfo
assert_no_sorry expected_infoGain_eq_mutualInfo
assert_no_sorry expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
assert_no_sorry klDivD_eq_zero_iff_of_ac
assert_no_sorry bayesSurprise_eq_zero_iff
assert_no_sorry bayesSurprise_all_zero_iff_mutualInfo_zero
assert_no_sorry bayesSurprise_all_zero_iff_indep
assert_no_sorry mutualInfo_eq_zero_iff_indep
assert_no_sorry infoGain_eq_zero_iff
assert_no_sorry boring_iff_live_hypotheses_agree
assert_no_sorry interesting_iff_live_hypotheses_disagree
assert_no_sorry mutualInfo_mixJoint_const
assert_no_sorry mutualInfo_mixJoint_of_one_live
assert_no_sorry reveal_prob
assert_no_sorry fst_reveal
assert_no_sorry snd_reveal
assert_no_sorry mutualInfo_reveal
assert_no_sorry boring_for_every_observer_of_H_zero
assert_no_sorry boring_for_every_observer_iff
assert_no_sorry bayesSurprise_reveal
assert_no_sorry bayesSurprise_reveal_eq_model_cost
assert_no_sorry reveal_two_part_code_length
assert_no_sorry reveal_surprise_minus_model_cost
assert_no_sorry bayesSurprise_prod
assert_no_sorry predictive_surprise_zero_of_product_law
assert_no_sorry reveal_prod_hypothesis_info_vs_predictive_surprise
assert_pure_kernel mixJoint
assert_pure_kernel evidence
assert_pure_kernel bayesUpdate
assert_pure_kernel infoGain
assert_pure_kernel condSnd
assert_pure_kernel bayesSurprise
assert_pure_kernel reveal
assert_pure_kernel evidence_nonneg
assert_pure_kernel evidence_le_one
assert_pure_kernel snd_mixJoint
assert_pure_kernel fst_mixJoint_prob
assert_pure_kernel exists_evidence_pos
assert_pure_kernel pos_of_bayesUpdate_pos
assert_pure_kernel evidence_bayesUpdate_pos
assert_pure_kernel infoGain_nonneg
assert_pure_kernel bayesUpdate_eq_prior_of_const_on_support
assert_pure_kernel bayesUpdate_const
assert_pure_kernel bayesSurprise_nonneg
assert_pure_kernel condSnd_mixJoint
assert_pure_kernel bayesSurprise_mixJoint
assert_pure_kernel bayesSurprise_mixJoint_of_not_pos
assert_pure_kernel H_mixJoint
assert_pure_kernel H_fst_mixJoint_eq_mutualInfo_add_condEntropy
assert_pure_kernel expected_bayesSurprise_eq_mutualInfo
assert_pure_kernel expected_infoGain_eq_mutualInfo
assert_pure_kernel expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
assert_pure_kernel klDivD_eq_zero_iff_of_ac
assert_pure_kernel bayesSurprise_eq_zero_iff
assert_pure_kernel bayesSurprise_all_zero_iff_mutualInfo_zero
assert_pure_kernel bayesSurprise_all_zero_iff_indep
assert_pure_kernel mutualInfo_eq_zero_iff_indep
assert_pure_kernel infoGain_eq_zero_iff
assert_pure_kernel boring_iff_live_hypotheses_agree
assert_pure_kernel interesting_iff_live_hypotheses_disagree
assert_pure_kernel mutualInfo_mixJoint_const
assert_pure_kernel mutualInfo_mixJoint_of_one_live
assert_pure_kernel reveal_prob
assert_pure_kernel fst_reveal
assert_pure_kernel snd_reveal
assert_pure_kernel mutualInfo_reveal
assert_pure_kernel boring_for_every_observer_of_H_zero
assert_pure_kernel boring_for_every_observer_iff
assert_pure_kernel bayesSurprise_reveal
assert_pure_kernel bayesSurprise_reveal_eq_model_cost
assert_pure_kernel reveal_two_part_code_length
assert_pure_kernel reveal_surprise_minus_model_cost
assert_pure_kernel bayesSurprise_prod
assert_pure_kernel predictive_surprise_zero_of_product_law
assert_pure_kernel reveal_prod_hypothesis_info_vs_predictive_surprise
end PhysProof.InformationTheory.Bayes
-- ============================================================
