/-
  Arrow of time paper (`main.tex`): complete Lean 4 formalization in a single file.

  Requirements: Lean 4 (toolchain `leanprover/lean4:v4.28.0`) and Mathlib (`v4.28.0`).
  The only import is `import Mathlib`; no other project files are needed.
  The file contains no `sorry` and no `axiom`.

  The sections below appear in dependency order; each corresponds to one part of
  the paper (see `VERIFICATION.md` for the claim-by-claim map).
-/
import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option autoImplicit false


/-! ════════════════════════════════════════════════════════════════════
    Part: Basic
    ════════════════════════════════════════════════════════════════════ -/

section BasicPart

/-!
# Finite probability laws, relative entropy, total variation and tests

This file sets up the statistical vocabulary of Section 2 of the paper
("Path laws, observations, and computational resources") for *finite* record spaces.

* A law on a finite type `α` is a function `P : α → ℝ` (`IsProb P`).
* `expect P f` is the expectation, `push f P` the push-forward `f_* P`,
  `chan K P` the image of `P` under a stochastic channel (Markov kernel) `K`.
* `KL P Q` is the relative entropy `D_KL(P ‖ Q)` (natural logarithm, nats),
  `TV P Q` is the total-variation distance `½ ∑ |P - Q|`.
* A (randomised) test is a function `A : α → [0,1]` (its acceptance probability);
  `adv P Q A = |E_P A - E_Q A|` is its distinguishing advantage.

Main results: Gibbs' inequality, the log-sum inequality, the data-processing inequality
(Eq. (dpi)) for deterministic maps and for channels, invariance under bijections,
the chain rule (Eq. (chain)), and the variational characterisation of total variation
(Eq. (tv)) together with the optimal equal-prior error `(1 - TV)/2`.
-/


open Finset Real

namespace Arrow

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- `P` is a probability law on the finite type `α`. -/
structure IsProb (P : α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  sum_one : ∑ x, P x = 1

/-- Expectation of `f` under the (finite) law `P`. -/
def expect (P : α → ℝ) (f : α → ℝ) : ℝ := ∑ x, P x * f x

/-- Push-forward `f_* P` of a law along a deterministic map. -/
def push [DecidableEq β] (f : α → β) (P : α → ℝ) : β → ℝ :=
  fun y => ∑ x ∈ univ.filter (fun x => f x = y), P x

/-- Image of a law under a stochastic channel `K x y = Prob(output y | input x)`. -/
def chan (K : α → β → ℝ) (P : α → ℝ) : β → ℝ := fun y => ∑ x, P x * K x y

/-- `K` is a stochastic channel (Markov kernel) between finite types. -/
structure IsChannel (K : α → β → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sum_one : ∀ x, ∑ y, K x y = 1

/-- Relative entropy (Kullback–Leibler divergence) in nats. -/
noncomputable def KL (P Q : α → ℝ) : ℝ := ∑ x, P x * Real.log (P x / Q x)

/-- Total-variation distance `½ ∑ |P - Q|`. -/
noncomputable def TV (P Q : α → ℝ) : ℝ := (1 / 2) * ∑ x, |P x - Q x|

/-- Absolute continuity `P ≪ Q` on a finite space. -/
def AbsCont (P Q : α → ℝ) : Prop := ∀ x, Q x = 0 → P x = 0

/-- A randomised test: its acceptance probability lies in `[0,1]`. -/
def IsTest (A : α → ℝ) : Prop := ∀ x, 0 ≤ A x ∧ A x ≤ 1

/-- Distinguishing advantage `|P[A=1] - Q[A=1]|` of a (randomised) test `A`. -/
noncomputable def adv (P Q : α → ℝ) (A : α → ℝ) : ℝ := |expect P A - expect Q A|

/-! ### Basic algebra of expectations and push-forwards -/

lemma expect_add (P f g : α → ℝ) : expect P (fun x => f x + g x) = expect P f + expect P g := by
  simp [expect, mul_add, sum_add_distrib]

lemma expect_const (P : α → ℝ) (hP : IsProb P) (c : ℝ) : expect P (fun _ => c) = c := by
  simp [expect, ← sum_mul, hP.sum_one]

lemma expect_mono {P f g : α → ℝ} (hP : ∀ x, 0 ≤ P x) (h : ∀ x, f x ≤ g x) :
    expect P f ≤ expect P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hP x)

lemma expect_push [DecidableEq β] (f : α → β) (P : α → ℝ) (g : β → ℝ) :
    expect (push f P) g = expect P (fun x => g (f x)) := by
  unfold expect push
  simp_rw [sum_mul]
  rw [← sum_fiberwise univ f (fun x => P x * g (f x))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x hx => ?_
  simp only [mem_filter] at hx
  rw [hx.2]

lemma IsProb.push [DecidableEq β] {P : α → ℝ} (hP : IsProb P) (f : α → β) :
    IsProb (push f P) where
  nonneg y := sum_nonneg fun x _ => hP.nonneg x
  sum_one := by
    unfold Arrow.push
    rw [sum_fiberwise univ f P, hP.sum_one]

lemma sum_push [DecidableEq β] (f : α → β) (P : α → ℝ) : ∑ y, push f P y = ∑ x, P x := by
  unfold push; rw [sum_fiberwise univ f P]

omit [Fintype β] in
/-- Push-forward along a bijection is precomposition with the inverse. -/
lemma push_equiv [DecidableEq β] (e : α ≃ β) (P : α → ℝ) : push e P = fun y => P (e.symm y) := by
  funext y
  unfold push
  rw [sum_eq_single (e.symm y)]
  · intro x hx hne
    simp only [mem_filter, mem_univ, true_and] at hx
    exact absurd (by rw [← hx]; simp) hne
  · simp

lemma IsProb.chan {P : α → ℝ} (hP : IsProb P) {K : α → β → ℝ} (hK : IsChannel K) :
    IsProb (chan K P) where
  nonneg y := sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (hK.nonneg x y)
  sum_one := by
    unfold Arrow.chan
    rw [sum_comm]
    simp_rw [← mul_sum, hK.sum_one, mul_one, hP.sum_one]

lemma expect_chan (K : α → β → ℝ) (P : α → ℝ) (g : β → ℝ) :
    expect (chan K P) g = expect P (fun x => ∑ y, K x y * g y) := by
  unfold expect chan
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

omit [Fintype γ] in
lemma push_push [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) (P : α → ℝ) :
    push g (push f P) = push (fun x => g (f x)) P := by
  funext z
  unfold push
  rw [← sum_fiberwise (univ.filter fun x => g (f x) = z) f P]
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact ⟨hx ▸ hy, hx⟩
    · intro hx; exact hx.2
  · symm
    refine sum_eq_zero fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    exact absurd (hx.2 ▸ hx.1) hy

end Arrow

end BasicPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Divergence
    ════════════════════════════════════════════════════════════════════ -/

section DivergencePart

/-!
# Gibbs, log-sum and data-processing inequalities

Eq. (dpi) of the paper: `D(C_* P ‖ C_* Q) ≤ D(P ‖ Q)` for deterministic and stochastic
observation channels, and equality for bijective observations.
-/


open Finset Real

namespace Arrow

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Termwise Gibbs inequality `p log(p/q) ≥ p - q`. -/
lemma mul_log_div_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp [hq]
  · have hq' : 0 < q := lt_of_le_of_ne hq (fun h' => (ne_of_gt h) (hpq h'.symm))
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq' h)
    have h2 : Real.log (p / q) = - Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have : p * (q / p - 1) = q - p := by field_simp
    nlinarith

omit [Fintype α] in
/-- Generalised Gibbs inequality on a finite set of records. -/
lemma gibbs_finset (s : Finset α) {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpq : ∀ x, q x = 0 → p x = 0) :
    ∑ x ∈ s, p x - ∑ x ∈ s, q x ≤ ∑ x ∈ s, p x * Real.log (p x / q x) := by
  rw [← sum_sub_distrib]
  exact sum_le_sum fun x _ => mul_log_div_ge_sub (hp x) (hq x) (hpq x)

/-- **Gibbs' inequality**: relative entropy is nonnegative. -/
theorem KL_nonneg {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q) :
    0 ≤ KL P Q := by
  have := gibbs_finset univ hP.nonneg hQ.nonneg hPQ
  rw [hP.sum_one, hQ.sum_one, sub_self] at this
  exact this

omit [Fintype α] in
/-- **Log-sum inequality.** -/
lemma log_sum_ineq (s : Finset α) {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpq : ∀ x, q x = 0 → p x = 0) :
    (∑ x ∈ s, p x) * Real.log ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) ≤
      ∑ x ∈ s, p x * Real.log (p x / q x) := by
  set Ps := ∑ x ∈ s, p x
  set Qs := ∑ x ∈ s, q x
  rcases (sum_nonneg fun x (_ : x ∈ s) => hp x).eq_or_lt with h0 | hPs
  · have hz : ∀ x ∈ s, p x = 0 := (sum_eq_zero_iff_of_nonneg fun x _ => hp x).mp h0.symm
    have hPs0 : Ps = 0 := h0.symm
    rw [hPs0, zero_mul, sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]]
  · have hQs : 0 < Qs := by
      obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, 0 < p x := by
        by_contra hcon
        push_neg at hcon
        have : Ps ≤ 0 := sum_nonpos fun x hx => hcon x hx
        linarith
      have hqx : 0 < q x := lt_of_le_of_ne (hq x) (fun h => (ne_of_gt hx) (hpq x h.symm))
      exact lt_of_lt_of_le hqx (single_le_sum (fun y _ => hq y) hxs)
    set c := Ps / Qs with hc
    have hcpos : 0 < c := div_pos hPs hQs
    have hg := gibbs_finset s hp (q := fun x => q x * c) (fun x => mul_nonneg (hq x) hcpos.le)
      (fun x hx => hpq x (by
        rcases mul_eq_zero.mp hx with h | h
        · exact h
        · exact absurd h (ne_of_gt hcpos)))
    have hsum : ∑ x ∈ s, q x * c = Ps := by
      rw [← sum_mul]; show Qs * (Ps / Qs) = Ps; field_simp
    rw [hsum, sub_self] at hg
    have key : ∀ x ∈ s, p x * Real.log (p x / (q x * c)) =
        p x * Real.log (p x / q x) - p x * Real.log c := by
      intro x _
      rcases (hp x).eq_or_lt with h | h
      · rw [← h]; simp
      · have hqx : 0 < q x := lt_of_le_of_ne (hq x) (fun h' => (ne_of_gt h) (hpq x h'.symm))
        rw [← mul_sub, ← Real.log_div (by positivity) hcpos.ne', div_div]
    rw [sum_congr rfl key, sum_sub_distrib, ← sum_mul] at hg
    linarith

/-- **Data-processing inequality** (Eq. (dpi)) for a deterministic observation `f`. -/
theorem KL_push_le [DecidableEq β] {P Q : α → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hPQ : AbsCont P Q) (f : α → β) :
    KL (push f P) (push f Q) ≤ KL P Q := by
  unfold KL push
  rw [← sum_fiberwise univ f (fun x => P x * Real.log (P x / Q x))]
  exact sum_le_sum fun y _ => log_sum_ineq _ hP hQ hPQ

omit [Fintype β] in
lemma AbsCont.push [DecidableEq β] {P Q : α → ℝ} (hQ : ∀ x, 0 ≤ Q x)
    (hPQ : AbsCont P Q) (f : α → β) : AbsCont (push f P) (push f Q) := by
  intro y hy
  unfold Arrow.push at *
  have : ∀ x ∈ univ.filter (fun x => f x = y), Q x = 0 :=
    (sum_eq_zero_iff_of_nonneg fun x _ => hQ x).mp hy
  exact sum_eq_zero fun x hx => hPQ x (this x hx)

/-- Relative entropy is invariant under a bijective observation. -/
theorem KL_push_equiv [DecidableEq β] (e : α ≃ β) (P Q : α → ℝ) :
    KL (push e P) (push e Q) = KL P Q := by
  rw [push_equiv, push_equiv]
  unfold KL
  exact Fintype.sum_equiv e.symm _ _ (fun y => rfl)

/-- Total variation is invariant under a bijective observation. -/
theorem TV_push_equiv [DecidableEq β] (e : α ≃ β) (P Q : α → ℝ) :
    TV (push e P) (push e Q) = TV P Q := by
  rw [push_equiv, push_equiv]
  unfold TV
  congr 1
  exact Fintype.sum_equiv e.symm _ _ (fun y => rfl)

/-- Total variation cannot increase under a deterministic observation. -/
theorem TV_push_le [DecidableEq β] (f : α → β) (P Q : α → ℝ) :
    TV (push f P) (push f Q) ≤ TV P Q := by
  unfold TV push
  gcongr
  rw [← sum_fiberwise univ f (fun x => |P x - Q x|)]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-! ### Joint laws and the channel data-processing inequality -/

/-- Joint law of input and channel output. -/
def joint (K : α → β → ℝ) (P : α → ℝ) : α × β → ℝ := fun z => P z.1 * K z.1 z.2

lemma chan_eq_push_joint (K : α → β → ℝ) (P : α → ℝ) [DecidableEq β] :
    chan K P = push Prod.snd (joint K P) := by
  funext y
  unfold chan push joint
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq']; simp

lemma KL_joint {P Q : α → ℝ} {K : α → β → ℝ} (hK : IsChannel K) : KL (joint K P) (joint K Q) = KL P Q := by
  unfold KL joint
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have : ∀ y, P x * K x y * Real.log (P x * K x y / (Q x * K x y)) =
      K x y * (P x * Real.log (P x / Q x)) := by
    intro y
    rcases (hK.nonneg x y).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [mul_div_mul_right _ _ h.ne']; ring
  simp_rw [this, ← sum_mul, hK.sum_one, one_mul]

/-- **Data-processing inequality for stochastic channels** (Eq. (dpi)). -/
theorem KL_chan_le {P Q : α → ℝ} {K : α → β → ℝ} (hK : IsChannel K) (hP : ∀ x, 0 ≤ P x)
    (hQ : ∀ x, 0 ≤ Q x) (hPQ : AbsCont P Q) : KL (chan K P) (chan K Q) ≤ KL P Q := by
  classical
  rw [chan_eq_push_joint, chan_eq_push_joint, ← KL_joint hK]
  refine KL_push_le (fun z => mul_nonneg (hP _) (hK.nonneg _ _))
    (fun z => mul_nonneg (hQ _) (hK.nonneg _ _)) ?_ _
  intro z hz
  simp only at hz ⊢
  rcases mul_eq_zero.mp hz with h | h
  · rw [hPQ _ h, zero_mul]
  · rw [h, mul_zero]

lemma AbsCont.chan {P Q : α → ℝ} {K : α → β → ℝ} (hK : IsChannel K)
    (hQ : ∀ x, 0 ≤ Q x) (hPQ : AbsCont P Q) : AbsCont (chan K P) (chan K Q) := by
  intro y hy
  unfold Arrow.chan at *
  have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hQ x) (hK.nonneg x y)).mp hy
  refine sum_eq_zero fun x _ => ?_
  rcases mul_eq_zero.mp (this x (mem_univ _)) with h | h
  · rw [hPQ x h, zero_mul]
  · rw [h, mul_zero]

/-- Total variation cannot increase under a stochastic channel. -/
theorem TV_chan_le {P Q : α → ℝ} {K : α → β → ℝ} (hK : IsChannel K) :
    TV (chan K P) (chan K Q) ≤ TV P Q := by
  unfold TV chan
  gcongr
  calc ∑ y, |∑ x, P x * K x y - ∑ x, Q x * K x y|
      ≤ ∑ y, ∑ x, |P x - Q x| * K x y := sum_le_sum fun y _ => by
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
        rw [← sub_mul, abs_mul, abs_of_nonneg (hK.nonneg x y)]
    _ = ∑ x, |P x - Q x| := by
        rw [sum_comm]; simp_rw [← mul_sum, hK.sum_one, mul_one]

/-! ### The chain rule, Eq. (chain) -/

/-- **Chain rule for relative entropy** (Eq. (chain)) for a deterministic observation,
for laws of full support: the divergence of the microscopic laws is the divergence of the
recorded laws plus the average divergence of the conditional laws given the record. -/
theorem KL_chain [DecidableEq β] {P Q : α → ℝ} (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x)
    (f : α → β) :
    KL P Q = KL (push f P) (push f Q) +
      ∑ y, push f P y * ∑ x ∈ univ.filter (fun x => f x = y),
        (P x / push f P y) * Real.log ((P x / push f P y) / (Q x / push f Q y)) := by
  unfold KL
  rw [← sum_fiberwise univ f (fun x => P x * Real.log (P x / Q x)), ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (univ.filter (fun x => f x = y)).eq_empty_or_nonempty with he | hne
  · simp [push, he]
  have hPy : 0 < push f P y := sum_pos (fun x _ => hP x) hne
  have hQy : 0 < push f Q y := sum_pos (fun x _ => hQ x) hne
  rw [mul_sum, ← sum_congr rfl (fun x _ => rfl), show push f P y * Real.log (push f P y / push f Q y)
    = ∑ x ∈ univ.filter (fun x => f x = y), P x * Real.log (push f P y / push f Q y) by
      rw [← sum_mul]; rfl, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hPx := hP x; have hQx := hQ x
  rw [← mul_assoc, mul_div_cancel₀ _ hPy.ne', ← mul_add, ← Real.log_mul (by positivity)
    (by positivity)]
  congr 2
  field_simp

end Arrow

end DivergencePart


/-! ════════════════════════════════════════════════════════════════════
    Part: Tests
    ════════════════════════════════════════════════════════════════════ -/

section TestsPart

/-!
# Tests, total variation and likelihood-ratio decisions

* Eq. (tv): `TV(P,Q) = sup_A |P(A=1) - Q(A=1)|`, attained by the likelihood-ratio test,
  and the optimal equal-prior error `(1 - TV)/2`.
* Proposition `prop:approx` (approximate likelihood decision).
* Likelihood identities for reversal-related laws (Eqs. (encodedift), (encodeddft)).
-/


open Finset Real

namespace Arrow

variable {α β : Type*} [Fintype α] [Fintype β]

lemma expect_sub_expect (P Q A : α → ℝ) :
    expect P A - expect Q A = ∑ x, (P x - Q x) * A x := by
  unfold expect; rw [← sum_sub_distrib]; simp [sub_mul]

/-- Every randomised test has advantage at most the total variation. -/
theorem adv_le_TV {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) {A : α → ℝ} (hA : IsTest A) :
    adv P Q A ≤ TV P Q := by
  unfold adv TV
  have h0 : ∑ x, (P x - Q x) = 0 := by rw [sum_sub_distrib, hP.sum_one, hQ.sum_one, sub_self]
  have : expect P A - expect Q A = ∑ x, (P x - Q x) * (A x - 1 / 2) := by
    rw [expect_sub_expect]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]
  rw [this, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have : |A x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hA x).1], by linarith [(hA x).2]⟩
  nlinarith [abs_nonneg (P x - Q x)]

/-- The likelihood-ratio (Neyman–Pearson) test: accept "forward" iff `P > Q`. -/
noncomputable def lrTest (P Q : α → ℝ) : α → ℝ := fun x => if Q x < P x then 1 else 0

omit [Fintype α] in
lemma lrTest_isTest (P Q : α → ℝ) : IsTest (lrTest P Q) := fun x => by
  unfold lrTest; split_ifs <;> norm_num

/-- The likelihood-ratio test attains the total variation. -/
theorem expect_lrTest {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    expect P (lrTest P Q) - expect Q (lrTest P Q) = TV P Q := by
  rw [expect_sub_expect]
  have h0 : ∑ x, (P x - Q x) = 0 := by rw [sum_sub_distrib, hP.sum_one, hQ.sum_one, sub_self]
  have key : ∀ x, |P x - Q x| = 2 * ((P x - Q x) * lrTest P Q x) - (P x - Q x) := by
    intro x; unfold lrTest
    split_ifs with h
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  unfold TV
  rw [sum_congr rfl (fun x _ => key x), sum_sub_distrib, ← mul_sum, h0]
  ring

/-- **Eq. (tv)**: total variation is the largest advantage of a randomised test. -/
theorem TV_isGreatest {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    IsGreatest {a | ∃ A, IsTest A ∧ a = adv P Q A} (TV P Q) := by
  refine ⟨⟨lrTest P Q, lrTest_isTest P Q, ?_⟩, ?_⟩
  · unfold adv; rw [expect_lrTest hP hQ, abs_of_nonneg]
    unfold TV; positivity
  · rintro a ⟨A, hA, rfl⟩; exact adv_le_TV hP hQ hA

/-- Equal-prior orientation error of a test that declares "forward" with probability `A`. -/
noncomputable def bayesErr (P Q A : α → ℝ) : ℝ :=
  (expect P (fun x => 1 - A x) + expect Q A) / 2

/-- The optimal equal-prior orientation error is `(1 - TV(P,Q))/2`. -/
theorem bayesErr_optimal {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    (∀ A, IsTest A → (1 - TV P Q) / 2 ≤ bayesErr P Q A) ∧
      bayesErr P Q (lrTest P Q) = (1 - TV P Q) / 2 := by
  have e : ∀ A, bayesErr P Q A = (1 - (expect P A - expect Q A)) / 2 := by
    intro A; unfold bayesErr
    have : expect P (fun x => 1 - A x) = 1 - expect P A := by
      unfold expect; simp [mul_sub, sum_sub_distrib, hP.sum_one]
    rw [this]; ring
  refine ⟨fun A hA => ?_, by rw [e, expect_lrTest hP hQ]⟩
  rw [e]
  have := adv_le_TV hP hQ hA
  unfold adv at this
  linarith [le_abs_self (expect P A - expect Q A)]

/-! ### Proposition `prop:approx`: approximate likelihood decision -/

/-- **Proposition (approximate likelihood decision).** If an efficiently computable statistic
`lhat` approximates the log-likelihood ratio `log(P/Q)` to within `δ` on every record,
then its sign test has advantage at least `TV(P,Q) - (e^δ - 1)`. -/
theorem approx_likelihood_decision {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q)
    (hPpos : ∀ x, 0 < P x) (hQpos : ∀ x, 0 < Q x) (lhat : α → ℝ) (δ : ℝ)
    (hδ : ∀ x, |lhat x - Real.log (P x / Q x)| ≤ δ) :
    TV P Q - (Real.exp δ - 1) ≤ adv P Q (fun x => if 0 < lhat x then 1 else 0) := by
  set A : α → ℝ := fun x => if 0 < lhat x then 1 else 0
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.sum_one
    simp at this
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ hne.some)
  refine le_trans ?_ (le_abs_self _)
  rw [← expect_lrTest hP hQ, expect_sub_expect, expect_sub_expect, sub_le_iff_le_add,
    ← sub_le_iff_le_add', ← sum_sub_distrib]
  have hterm : ∀ x, (P x - Q x) * lrTest P Q x - (P x - Q x) * A x ≤ (Real.exp δ - 1) * Q x := by
    intro x
    have hP' := hPpos x; have hQ' := hQpos x
    have hl := hδ x
    rw [abs_le] at hl
    have hlog : Real.log (P x / Q x) = Real.log (P x) - Real.log (Q x) :=
      Real.log_div hP'.ne' hQ'.ne'
    have hed : 1 ≤ Real.exp δ := Real.one_le_exp hδ0
    unfold lrTest
    simp only [A]
    split_ifs with h1 h2 h2
    · nlinarith
    · -- `P > Q` but `lhat ≤ 0`: then `log(P/Q) ≤ δ`
      have : Real.log (P x / Q x) ≤ δ := by linarith
      have h3 : P x / Q x ≤ Real.exp δ := by
        rw [← Real.exp_log (div_pos hP' hQ')]; exact Real.exp_le_exp.mpr this
      rw [div_le_iff₀ hQ'] at h3
      nlinarith
    · -- `P ≤ Q` but `lhat > 0`: then `log(P/Q) > -δ`
      have : -δ ≤ Real.log (P x / Q x) := by linarith
      have h3 : Real.exp (-δ) ≤ P x / Q x := by
        rw [← Real.exp_log (div_pos hP' hQ')]; exact Real.exp_le_exp.mpr this
      rw [le_div_iff₀ hQ'] at h3
      have h4 : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
        have : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-δ)]
      nlinarith
    · nlinarith
  calc ∑ x, ((P x - Q x) * lrTest P Q x - (P x - Q x) * A x)
      ≤ ∑ x, (Real.exp δ - 1) * Q x := sum_le_sum fun x _ => hterm x
    _ = Real.exp δ - 1 := by rw [← mul_sum, hQ.sum_one, mul_one]

end Arrow

end TestsPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Likelihood
    ════════════════════════════════════════════════════════════════════ -/

section LikelihoodPart

/-!
# Likelihood identities, variational formulas and binary certificates

* Reversal-related laws `Q = P ∘ τ` with an involution `τ`:
  antisymmetry of the log-likelihood, the integral fluctuation identity `E_P e^{-ℓ} = 1`
  and the detailed fluctuation relation (Eqs. (encodedift), (encodeddft)); equality of the
  laws of time-reversal-even statistics.
* Donsker–Varadhan variational formula (Eq. (dv)) and Jensen's inequality.
* Binary data processing (Eq. (binarydpi)) and the binary lower bound (Eq. (binarylower)).
-/


open Finset Real

namespace Arrow

variable {α β : Type*} [Fintype α] [Fintype β]

/-! ### Reversal-related laws -/

/-- Log-likelihood ratio `ℓ = log(P/Q)`. -/
noncomputable def llr (P Q : α → ℝ) : α → ℝ := fun x => Real.log (P x / Q x)

omit [Fintype α] in
/-- For `Q = P ∘ τ` with `τ` an involution, the log-likelihood ratio is odd under `τ`. -/
theorem llr_reversal (P : α → ℝ) (τ : α → α) (hτ : Function.Involutive τ) (x : α) :
    llr P (fun y => P (τ y)) (τ x) = - llr P (fun y => P (τ y)) x := by
  unfold llr
  show Real.log (P (τ x) / P (τ (τ x))) = -Real.log (P x / P (τ x))
  rw [hτ x, ← Real.log_inv, inv_div]

/-- **Integral fluctuation identity** `E_P e^{-ℓ} = 1` for `Q = P ∘ τ`, `P > 0`. -/
theorem integral_fluctuation {P : α → ℝ} (hP : IsProb P) (hpos : ∀ x, 0 < P x) (τ : α → α)
    (hτ : Function.Involutive τ) :
    expect P (fun x => Real.exp (- llr P (fun y => P (τ y)) x)) = 1 := by
  unfold expect llr
  have : ∀ x, P x * Real.exp (- Real.log (P x / P (τ x))) = P (τ x) := by
    intro x
    rw [Real.exp_neg, Real.exp_log (div_pos (hpos x) (hpos (τ x)))]
    field_simp [(hpos x).ne']
  simp_rw [this]
  rw [Fintype.sum_equiv (Function.Involutive.toPerm τ hτ) (fun x => P (τ x)) P (fun x => rfl),
    hP.sum_one]

/-- **Detailed fluctuation relation** `P(ℓ = u) = e^u P(ℓ = -u)` for `Q = P ∘ τ`, `P > 0`. -/
theorem detailed_fluctuation {P : α → ℝ} (hpos : ∀ x, 0 < P x) (τ : α → α)
    (hτ : Function.Involutive τ) (u : ℝ) :
    ∑ x ∈ univ.filter (fun x => llr P (fun y => P (τ y)) x = u), P x =
      Real.exp u * ∑ x ∈ univ.filter (fun x => llr P (fun y => P (τ y)) x = -u), P x := by
  set ℓ := llr P (fun y => P (τ y))
  rw [mul_sum]
  -- reindex the right-hand side by `τ`
  have hre : ∑ x ∈ univ.filter (fun x => ℓ x = -u), Real.exp u * P x =
      ∑ x ∈ univ.filter (fun x => ℓ x = u), Real.exp u * P (τ x) := by
    refine Finset.sum_nbij' τ τ ?_ ?_ (fun x _ => hτ x) (fun x _ => hτ x) ?_
    · intro x hx
      have hx' : ℓ x = -u := by simpa using hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show ℓ (τ x) = -ℓ x from llr_reversal P τ hτ x, hx', neg_neg]
    · intro x hx
      have hx' : ℓ x = u := by simpa using hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show ℓ (τ x) = -ℓ x from llr_reversal P τ hτ x, hx']
    · intro x _; rw [hτ x]
  rw [hre]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [← hx]
  simp only [ℓ, llr]
  rw [Real.exp_log (div_pos (hpos x) (hpos (τ x)))]
  field_simp [(hpos (τ x)).ne']

omit [Fintype β] in
/-- A time-reversal-even statistic (`g ∘ τ = g`) has the same law under `P` and `P ∘ τ`;
e.g. the absolute current `|2|Z| - m|` of the ring record. -/
theorem push_even_statistic [DecidableEq β] (P : α → ℝ) (τ : α → α) (hτ : Function.Involutive τ)
    (g : α → β) (hg : ∀ x, g (τ x) = g x) : push g (fun y => P (τ y)) = push g P := by
  funext b
  unfold push
  refine Finset.sum_nbij' τ τ ?_ ?_ (fun x _ => hτ x) (fun x _ => hτ x) (fun x _ => rfl)
  · intro x hx
    have hx' : g x = b := by simpa using hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hg, hx']
  · intro x hx
    have hx' : g x = b := by simpa using hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hg, hx']

omit [Fintype α] in
/-- For an involution, the push-forward along `τ` is precomposition with `τ`. -/
lemma push_involutive [DecidableEq α] [Fintype α] (P : α → ℝ) (τ : α → α)
    (hτ : Function.Involutive τ) : push τ P = fun y => P (τ y) := by
  have := push_equiv (Function.Involutive.toPerm τ hτ) P
  simpa using this

/-! ### Jensen and the Donsker–Varadhan formula -/

/-- Jensen's inequality `E_Q f ≤ log E_Q e^f`. -/
theorem expect_le_log_expect_exp {Q : α → ℝ} (hQ : IsProb Q) (f : α → ℝ) :
    expect Q f ≤ Real.log (expect Q (fun x => Real.exp (f x))) := by
  set c := expect Q f
  have h : Real.exp c ≤ expect Q (fun x => Real.exp (f x)) := by
    have : ∀ x, Real.exp c * (f x - c + 1) ≤ Real.exp (f x) := by
      intro x
      have := Real.add_one_le_exp (f x - c)
      rw [Real.exp_sub] at this
      have hc := Real.exp_pos c
      rw [le_div_iff₀ hc] at this
      linarith
    calc Real.exp c = expect Q (fun x => Real.exp c * (f x - c + 1)) := by
          unfold expect
          simp_rw [mul_add, mul_sub, mul_one, mul_left_comm _ (Real.exp c),
            sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hQ.sum_one]
          simp only [c, expect]; ring
      _ ≤ _ := expect_mono hQ.nonneg this
  calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos c) h

/-- Donsker–Varadhan objective `E_P f - log E_Q e^f`. -/
noncomputable def dvObj (P Q f : α → ℝ) : ℝ :=
  expect P f - Real.log (expect Q (fun x => Real.exp (f x)))

/-- **Donsker–Varadhan upper bound** (Eq. (dv)): every score gives a lower bound on KL. -/
theorem dvObj_le_KL {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q)
    (f : α → ℝ) : dvObj P Q f ≤ KL P Q := by
  set Z := expect Q (fun x => Real.exp (f x))
  have hne : Nonempty α := by
    by_contra h; rw [not_nonempty_iff] at h; have := hP.sum_one; simp at this
  have hZ : 0 < Z := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < Q x := by
      by_contra h; push_neg at h
      have : ∑ x, Q x ≤ 0 := sum_nonpos fun x _ => h x
      linarith [hQ.sum_one]
    exact lt_of_lt_of_le (mul_pos hx (Real.exp_pos _))
      (single_le_sum (f := fun x => Q x * Real.exp (f x))
        (fun y _ => mul_nonneg (hQ.nonneg y) (Real.exp_pos _).le) (mem_univ x))
  set Qf : α → ℝ := fun x => Q x * Real.exp (f x) / Z
  have hQf : IsProb Qf := ⟨fun x => div_nonneg (mul_nonneg (hQ.nonneg x) (Real.exp_pos _).le)
      hZ.le, by simp only [Qf]; rw [← sum_div]; exact div_self hZ.ne'⟩
  have hPQf : AbsCont P Qf := by
    intro x hx
    simp only [Qf, div_eq_zero_iff, mul_eq_zero, (Real.exp_pos _).ne', or_false,
      hZ.ne'] at hx
    exact hPQ x hx
  have h0 := KL_nonneg hP hQf hPQf
  have hexp : KL P Qf = KL P Q - expect P f + Real.log Z := by
    unfold KL expect
    rw [← sum_sub_distrib, show Real.log Z = ∑ x, P x * Real.log Z by
      rw [← sum_mul, hP.sum_one, one_mul], ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (hP.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hq : 0 < Q x := lt_of_le_of_ne (hQ.nonneg x) (fun h' => h.ne' (hPQ x h'.symm))
      simp only [Qf]
      rw [show P x / (Q x * Real.exp (f x) / Z) = (P x / Q x) * Z / Real.exp (f x) by
        field_simp]
      rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
        hZ.ne', Real.log_exp]
      ring
  unfold dvObj
  linarith

/-- **Donsker–Varadhan formula** (Eq. (dv)): for laws of full support the supremum of the
objective is attained at the likelihood score `log(P/Q)` and equals `D(P‖Q)`. -/
theorem KL_isGreatest_dvObj {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q)
    (hPpos : ∀ x, 0 < P x) (hQpos : ∀ x, 0 < Q x) :
    IsGreatest (Set.range (dvObj P Q)) (KL P Q) := by
  refine ⟨⟨llr P Q, ?_⟩, ?_⟩
  · unfold dvObj llr expect KL
    have : ∀ x, Q x * Real.exp (Real.log (P x / Q x)) = P x := by
      intro x; rw [Real.exp_log (div_pos (hPpos x) (hQpos x))]; field_simp [(hQpos x).ne']
    simp_rw [this, hP.sum_one, Real.log_one, sub_zero]
  · rintro _ ⟨f, rfl⟩
    exact dvObj_le_KL hP hQ (fun x h => absurd h (hQpos x).ne') f

end Arrow

end LikelihoodPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Binary
    ════════════════════════════════════════════════════════════════════ -/

section BinaryPart

/-!
# Binary experiments, contamination, coupling and Hellinger bounds

* Eq. (binarydpi): `D(P‖Q) ≥ d_bin(P(A=1) ‖ Q(A=1))` for every (randomised) test.
* Eq. (binarylower): if a test has both orientation errors at most `α < 1/2` then
  `D(P‖Q) ≥ (1 - 2α) log((1-α)/α)`.
* Proposition `prop:contamination` (Eqs. (contamcap), (contamtv)) and the realisation of the
  contamination by a single common reversal channel (Eq. (contamchannel)).
* Eq. (transferadv): coupling transfer of distinguishing advantage.
* Eqs. (hellinger), (hellingertv): Hellinger affinity and the two-sided TV bounds.
-/


open Finset Real

namespace Arrow

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The Bernoulli law on `Bool` with `P(true) = u`. -/
def bern (u : ℝ) : Bool → ℝ := fun b => if b then u else 1 - u

lemma bern_isProb {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsProb (bern u) :=
  ⟨fun b => by cases b <;> simp [bern] <;> linarith, by simp [bern]⟩

/-- Binary relative entropy `d_bin(u‖v)`. -/
noncomputable def dbin (u v : ℝ) : ℝ :=
  u * Real.log (u / v) + (1 - u) * Real.log ((1 - u) / (1 - v))

lemma KL_bern (u v : ℝ) : KL (bern u) (bern v) = dbin u v := by
  simp [KL, bern, dbin]

/-- The channel turning a randomised test into its binary decision. -/
def testChan (A : α → ℝ) : α → Bool → ℝ := fun x b => if b then A x else 1 - A x

omit [Fintype α] in
lemma testChan_isChannel {A : α → ℝ} (hA : IsTest A) : IsChannel (testChan A) :=
  ⟨fun x b => by cases b <;> simp [testChan] <;> linarith [(hA x).1, (hA x).2],
    fun x => by simp [testChan]⟩

lemma chan_testChan {P : α → ℝ} (hP : IsProb P) (A : α → ℝ) :
    chan (testChan A) P = bern (expect P A) := by
  funext b
  cases b
  · simp only [chan, testChan, bern, expect, Bool.false_eq_true, if_false]
    simp [mul_sub, sum_sub_distrib, hP.sum_one]
  · simp [chan, testChan, bern, expect]

/-- **Eq. (binarydpi)**: binary data processing for an arbitrary (randomised) classifier. -/
theorem dbin_le_KL {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q)
    {A : α → ℝ} (hA : IsTest A) : dbin (expect P A) (expect Q A) ≤ KL P Q := by
  rw [← KL_bern, ← chan_testChan hP, ← chan_testChan hQ]
  exact KL_chan_le (testChan_isChannel hA) hP.nonneg hQ.nonneg hPQ

lemma absCont_bern_test {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q)
    {A : α → ℝ} (hA : IsTest A) : AbsCont (bern (expect P A)) (bern (expect Q A)) := by
  rw [← chan_testChan hP, ← chan_testChan hQ]
  exact AbsCont.chan (testChan_isChannel hA) hQ.nonneg hPQ

/-- Garbling of binary experiments: if `u ≥ 1 - a` and `v ≤ a` with `a < 1/2` then
`(1-a, a)` is a garbling of `(u, v)`, hence `d_bin(1-a‖a) ≤ d_bin(u‖v)`. -/
lemma dbin_boundary_le {a u v : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) (hu : 1 - a ≤ u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ a) (hac : AbsCont (bern u) (bern v)) :
    dbin (1 - a) a ≤ dbin u v := by
  set d := u - v with hd
  have hdpos : 1 - 2 * a ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  set k := (1 - 2 * a) / d with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hd0.le
  have hk1 : k ≤ 1 := (div_le_one hd0).mpr hdpos
  set t := a - v * k
  set s := t + k
  have ht0 : 0 ≤ t := by nlinarith
  have hs1 : s ≤ 1 := by
    have hkd : k * d = 1 - 2 * a := by rw [hk]; field_simp
    have : (1 - v) * k ≤ 1 - a := by
      have h1 : (1 - v) * (1 - 2 * a) ≤ (1 - a) * d := by nlinarith
      have h2 : (1 - v) * k * d ≤ (1 - a) * d := by rw [mul_assoc, hkd]; exact h1
      exact le_of_mul_le_mul_right h2 hd0
    simp only [s, t]; nlinarith
  let G : Bool → Bool → ℝ := fun b c =>
    if c then (if b then s else t) else 1 - (if b then s else t)
  have hG : IsChannel G := ⟨fun b c => by
      cases b <;> cases c <;> simp [G] <;> nlinarith, fun b => by simp [G]⟩
  have hout : ∀ w, chan G (bern w) = bern (t + w * k) := by
    intro w; funext c
    cases c <;> simp [chan, G, bern, s] <;> ring
  have hu' : t + u * k = 1 - a := by
    have hkd : k * d = 1 - 2 * a := by rw [hk]; field_simp
    simp only [t]; nlinarith
  have hv' : t + v * k = a := by simp only [t]; ring
  have := KL_chan_le hG (bern_isProb (by linarith) hu1).nonneg
    (bern_isProb hv0 (by linarith)).nonneg hac
  rwa [hout, hout, hu', hv', KL_bern, KL_bern] at this

lemma dbin_boundary (a : ℝ) (ha0 : 0 < a) :
    dbin (1 - a) a = (1 - 2 * a) * Real.log ((1 - a) / a) := by
  unfold dbin
  rw [show 1 - (1 - a) = a by ring, show a / (1 - a) = ((1 - a) / a)⁻¹ by
    field_simp, Real.log_inv]
  ring

/-- **Eq. (binarylower)**: a test whose two orientation errors are both at most `α < 1/2`
certifies `D(P‖Q) ≥ (1 - 2α) log((1-α)/α)`. -/
theorem KL_ge_of_test_errors {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q)
    {A : α → ℝ} (hA : IsTest A) {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (hfwd : 1 - a ≤ expect P A) (hrev : expect Q A ≤ a) :
    (1 - 2 * a) * Real.log ((1 - a) / a) ≤ KL P Q := by
  have hE1 : expect P A ≤ 1 := by
    calc expect P A ≤ expect P (fun _ => 1) := expect_mono hP.nonneg fun x => (hA x).2
      _ = 1 := expect_const P hP 1
  have hE0 : 0 ≤ expect Q A := by
    calc (0 : ℝ) = expect Q (fun _ => 0) := (expect_const Q hQ 0).symm
      _ ≤ _ := expect_mono hQ.nonneg fun x => (hA x).1
  rw [← dbin_boundary a ha0]
  exact (dbin_boundary_le ha0 ha hfwd hE1 hE0 hrev (absCont_bern_test hP hQ hPQ hA)).trans
    (dbin_le_KL hP hQ hPQ hA)

/-! ### Symmetric orientation contamination (Proposition `prop:contamination`) -/

/-- The mixture `(1-ε) P + ε Q`. -/
def mix (ε : ℝ) (P Q : α → ℝ) : α → ℝ := fun x => (1 - ε) * P x + ε * Q x

lemma mix_isProb {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) : IsProb (mix ε P Q) :=
  ⟨fun x => by unfold mix; nlinarith [hP.nonneg x, hQ.nonneg x],
    by simp [mix, sum_add_distrib, ← mul_sum, hP.sum_one, hQ.sum_one]⟩

/-- **Eq. (contamcap)**: the contaminated likelihood ratio is bounded, hence so is the KL. -/
theorem contam_KL_le {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1 / 2) :
    KL (mix ε P Q) (mix ε Q P) ≤ Real.log ((1 - ε) / ε) := by
  have hPe := mix_isProb hP hQ h0.le (by linarith)
  calc KL (mix ε P Q) (mix ε Q P)
      ≤ ∑ x, mix ε P Q x * Real.log ((1 - ε) / ε) := by
        refine sum_le_sum fun x _ => ?_
        have hp := hP.nonneg x; have hq := hQ.nonneg x
        rcases (hPe.nonneg x).eq_or_lt with h | h
        · rw [← h]; simp
        · refine mul_le_mul_of_nonneg_left ?_ h.le
          have hQe : 0 < mix ε Q P x := by
            unfold mix at h ⊢
            by_contra hc; push_neg at hc
            nlinarith
          refine Real.log_le_log (div_pos h hQe) ?_
          rw [div_le_div_iff₀ hQe h0]
          unfold mix; nlinarith
    _ = Real.log ((1 - ε) / ε) := by rw [← sum_mul, hPe.sum_one, one_mul]

/-- **Eq. (contamtv)**: total variation is multiplied by `1 - 2ε`. -/
theorem contam_TV (P Q : α → ℝ) {ε : ℝ} (h1 : ε ≤ 1 / 2) :
    TV (mix ε P Q) (mix ε Q P) = (1 - 2 * ε) * TV P Q := by
  unfold TV mix
  have : ∀ x, |(1 - ε) * P x + ε * Q x - ((1 - ε) * Q x + ε * P x)| =
      (1 - 2 * ε) * |P x - Q x| := by
    intro x
    rw [show (1 - ε) * P x + ε * Q x - ((1 - ε) * Q x + ε * P x) = (1 - 2 * ε) * (P x - Q x)
      by ring, abs_mul, abs_of_nonneg (by linarith)]
  simp_rw [this, ← mul_sum]; ring

/-- Each contaminated law is within `ε` of the original law in total variation. -/
theorem contam_TV_close (P Q : α → ℝ) (hP : IsProb P) (hQ : IsProb Q) {ε : ℝ} (h0 : 0 ≤ ε) :
    TV (mix ε P Q) P ≤ ε := by
  unfold TV mix
  have : ∀ x, |(1 - ε) * P x + ε * Q x - P x| ≤ ε * (P x + Q x) := by
    intro x
    rw [show (1 - ε) * P x + ε * Q x - P x = ε * (Q x - P x) by ring, abs_mul,
      abs_of_nonneg h0]
    have := abs_sub_le_iff.mpr (⟨by linarith [hP.nonneg x, hQ.nonneg x],
      by linarith [hP.nonneg x, hQ.nonneg x]⟩ : Q x - P x ≤ P x + Q x ∧ P x - Q x ≤ P x + Q x)
    exact mul_le_mul_of_nonneg_left this h0
  calc 1 / 2 * ∑ x, |(1 - ε) * P x + ε * Q x - P x| ≤ 1 / 2 * ∑ x, ε * (P x + Q x) := by
        gcongr with x; exact this x
    _ = ε := by rw [← mul_sum, sum_add_distrib, hP.sum_one, hQ.sum_one]; ring

/-- **Eq. (contamchannel)**: the contamination is produced by one hypothesis-independent
channel which applies the public reversal `τ` with probability `ε`. -/
def contamChan [DecidableEq α] (ε : ℝ) (τ : α → α) : α → α → ℝ :=
  fun r r' => (1 - ε) * (if r' = r then 1 else 0) + ε * (if r' = τ r then 1 else 0)

theorem contamChan_isChannel [DecidableEq α] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (τ : α → α) :
    IsChannel (contamChan ε τ) :=
  ⟨fun r r' => by unfold contamChan; split_ifs <;> nlinarith, fun r => by
    simp [contamChan, sum_add_distrib]⟩

theorem chan_contamChan [DecidableEq α] (ε : ℝ) (P : α → ℝ) (τ : α → α)
    (hτ : Function.Involutive τ) :
    chan (contamChan ε τ) P = mix ε P (fun y => P (τ y)) ∧
      chan (contamChan ε τ) (fun y => P (τ y)) = mix ε (fun y => P (τ y)) P := by
  have key : ∀ (R : α → ℝ) y, chan (contamChan ε τ) R y = (1 - ε) * R y + ε * R (τ y) := by
    intro R y
    unfold chan contamChan
    simp only [mul_add, sum_add_distrib]
    congr 1
    · simp [mul_comm, mul_ite]
    · have : ∀ x, (y = τ x ↔ x = τ y) := fun x =>
        ⟨fun h => by rw [h, hτ x], fun h => by rw [h, hτ y]⟩
      simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      ring
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · rw [key]; rfl
  · rw [key, hτ y]; rfl

/-! ### Coupling and transfer of advantage (Eq. (transferadv)) -/

/-- If two laws are within `δ` in total variation, every test changes by at most `δ`. -/
lemma expect_close {P P' : α → ℝ} (hP : IsProb P) (hP' : IsProb P') {A : α → ℝ}
    (hA : IsTest A) {δ : ℝ} (h : TV P' P ≤ δ) : |expect P' A - expect P A| ≤ δ :=
  (adv_le_TV hP' hP hA).trans h

/-- **Coupling inequality**: if `J` couples `P'` and `P` and the two coordinates differ with
probability at most `δ`, then `TV(P', P) ≤ δ`. -/
theorem TV_le_of_coupling [DecidableEq α] {J : α × α → ℝ} (hJ : ∀ z, 0 ≤ J z)
    {P P' : α → ℝ} (h1 : ∀ x, P' x = ∑ y, J (x, y)) (h2 : ∀ x, P x = ∑ y, J (y, x)) {δ : ℝ}
    (hδ : ∑ z ∈ univ.filter (fun z : α × α => z.1 ≠ z.2), J z ≤ δ) : TV P' P ≤ δ := by
  unfold TV
  have hx : ∀ x, |P' x - P x| ≤ ∑ y ∈ univ.filter (fun y => y ≠ x), (J (x, y) + J (y, x)) := by
    intro x
    rw [h1, h2, ← sum_filter_add_sum_filter_not univ (fun y => y ≠ x) (fun y => J (x, y)),
      ← sum_filter_add_sum_filter_not univ (fun y => y ≠ x) (fun y => J (y, x))]
    have : ∑ y ∈ univ.filter (fun y => ¬ y ≠ x), J (x, y) =
        ∑ y ∈ univ.filter (fun y => ¬ y ≠ x), J (y, x) := by
      refine sum_congr rfl fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and, not_not] at hy
      rw [hy]
    rw [this, add_sub_add_right_eq_sub, sum_add_distrib]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sum_nonneg fun y _ => hJ _), abs_of_nonneg (sum_nonneg fun y _ => hJ _)]
  have hsum : ∑ x, ∑ y ∈ univ.filter (fun y => y ≠ x), (J (x, y) + J (y, x)) =
      2 * ∑ z ∈ univ.filter (fun z : α × α => z.1 ≠ z.2), J z := by
    simp_rw [sum_add_distrib]
    have hR : ∑ z ∈ univ.filter (fun z : α × α => z.1 ≠ z.2), J z =
        ∑ a, ∑ b, if a ≠ b then J (a, b) else 0 := by
      rw [sum_filter, Fintype.sum_prod_type]
    have e1 : ∑ x, ∑ y ∈ univ.filter (fun y => y ≠ x), J (x, y) =
        ∑ z ∈ univ.filter (fun z : α × α => z.1 ≠ z.2), J z := by
      rw [hR]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_filter]
      simp only [ne_comm]
    have e2 : ∑ x, ∑ y ∈ univ.filter (fun y => y ≠ x), J (y, x) =
        ∑ z ∈ univ.filter (fun z : α × α => z.1 ≠ z.2), J z := by
      rw [hR]
      simp_rw [sum_filter]
      rw [sum_comm]
    rw [e1, e2]; ring
  calc 1 / 2 * ∑ x, |P' x - P x| ≤ 1 / 2 * ∑ x, ∑ y ∈ univ.filter (fun y => y ≠ x),
        (J (x, y) + J (y, x)) := by gcongr with x; exact hx x
    _ ≤ δ := by rw [hsum]; linarith

/-- **Eq. (transferadv)**: an imperfect recorder whose outputs are within `δ` of the ideal
outputs (e.g. by a coupling with failure probability `δ`) under each orientation changes any
distinguishing advantage by at most `2δ`. -/
theorem adv_transfer {P Q P' Q' : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hP' : IsProb P')
    (hQ' : IsProb Q') {A : α → ℝ} (hA : IsTest A) {δ : ℝ} (h1 : TV P' P ≤ δ)
    (h2 : TV Q' Q ≤ δ) : adv P' Q' A ≤ adv P Q A + 2 * δ := by
  unfold adv
  have a1 := expect_close hP hP' hA h1
  have a2 := expect_close hQ hQ' hA h2
  rw [abs_sub_comm] at a2
  have t1 := abs_sub_le (expect P' A) (expect P A) (expect Q' A)
  have t2 := abs_sub_le (expect P A) (expect Q A) (expect Q' A)
  linarith

/-! ### Hellinger affinity and Rényi divergences (Appendix `app:weakdrive`) -/

/-- Hellinger affinity `ρ = ∑ √(P Q)`. -/
noncomputable def hellinger (P Q : α → ℝ) : ℝ := ∑ x, Real.sqrt (P x * Q x)

/-- Rényi divergence of order `a ≠ 1`. -/
noncomputable def renyi (a : ℝ) (P Q : α → ℝ) : ℝ :=
  1 / (a - 1) * Real.log (∑ x, P x ^ a * Q x ^ (1 - a))

lemma TV_eq_one_sub_sum_min {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    TV P Q = 1 - ∑ x, min (P x) (Q x) := by
  unfold TV
  have : ∀ x, |P x - Q x| = P x + Q x - 2 * min (P x) (Q x) := by
    intro x
    rcases le_total (P x) (Q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [this, sum_sub_distrib, sum_add_distrib, hP.sum_one, hQ.sum_one, ← mul_sum]
  ring

/-- **Eq. (hellingertv)**: `1 - ρ ≤ TV(P,Q) ≤ √(1 - ρ²)`. -/
theorem hellinger_TV_bounds {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    1 - hellinger P Q ≤ TV P Q ∧ TV P Q ≤ Real.sqrt (1 - hellinger P Q ^ 2) := by
  constructor
  · rw [TV_eq_one_sub_sum_min hP hQ]
    have : ∀ x, min (P x) (Q x) ≤ Real.sqrt (P x * Q x) := by
      intro x
      apply Real.le_sqrt_of_sq_le
      rcases le_total (P x) (Q x) with h | h
      · rw [min_eq_left h]; nlinarith [hP.nonneg x]
      · rw [min_eq_right h]; nlinarith [hQ.nonneg x]
    unfold hellinger
    linarith [sum_le_sum fun x (_ : x ∈ univ) => this x]
  · have hTV : 0 ≤ TV P Q := by unfold TV; positivity
    apply Real.le_sqrt_of_sq_le
    set a := fun x => Real.sqrt (P x)
    set b := fun x => Real.sqrt (Q x)
    have ha : ∀ x, a x ^ 2 = P x := fun x => Real.sq_sqrt (hP.nonneg x)
    have hb : ∀ x, b x ^ 2 = Q x := fun x => Real.sq_sqrt (hQ.nonneg x)
    have hab : ∀ x, a x * b x = Real.sqrt (P x * Q x) := fun x =>
      (Real.sqrt_mul (hP.nonneg x) _).symm
    have habs : ∀ x, |P x - Q x| = |a x - b x| * (a x + b x) := by
      intro x
      rw [← ha, ← hb, show a x ^ 2 - b x ^ 2 = (a x - b x) * (a x + b x) by ring, abs_mul,
        abs_of_nonneg (a := a x + b x) (by positivity)]
    have CS := sum_mul_sq_le_sq_mul_sq univ (fun x => |a x - b x|) (fun x => a x + b x)
    have e1 : ∑ x, |a x - b x| ^ 2 = 2 - 2 * hellinger P Q := by
      unfold hellinger
      simp_rw [sq_abs, sub_sq, sum_add_distrib, sum_sub_distrib, ha, hb, hP.sum_one,
        hQ.sum_one, mul_assoc, ← mul_sum, hab]
      ring
    have e2 : ∑ x, (a x + b x) ^ 2 = 2 + 2 * hellinger P Q := by
      unfold hellinger
      simp_rw [add_sq, sum_add_distrib, ha, hb, hP.sum_one, hQ.sum_one, mul_assoc, ← mul_sum,
        hab]
      ring
    rw [e1, e2] at CS
    unfold TV
    simp_rw [habs]
    nlinarith

end Arrow

end BinaryPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Computation
    ════════════════════════════════════════════════════════════════════ -/

section ComputationPart

/-!
# Computational resources, negligible functions and hybrid arguments

The paper measures observers by randomised Boolean circuits of bounded size (Eq. (adv)).
Circuit complexity itself is *not* re-developed here: a resource-bounded observer class is
represented abstractly by a set `T` of randomised tests (`T s` = tests computable by circuits of
size at most `s`). The only facts about circuits that the paper's reductions use are
*closure properties* (composing a circuit of size `s` with an efficient sampler / channel costs
an additional polynomial `c`). These established facts of complexity theory are carried as
explicit hypotheses of each reduction theorem.

* `AdvLE T P Q b` : every test of the class has advantage at most `b`
  (i.e. `Adv_s(P,Q) ≤ b`).
* `Negligible`, `PolyBounded` and their closure properties.
* The product (independent-records) law and the hybrid argument of
  Proposition `prop:many`.
* Eq. (compdpi): efficient hypothesis-independent post-processing.
-/


open Finset Real Filter

namespace Arrow

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `Adv_T(P,Q) ≤ b`: every randomised test in the class `T` has advantage at most `b`. -/
def AdvLE (T : Set (α → ℝ)) (P Q : α → ℝ) (b : ℝ) : Prop :=
  ∀ A ∈ T, IsTest A → adv P Q A ≤ b

/-- A function `ε(n)` is negligible: for every `c` it is eventually at most `n^{-c}`. -/
def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, |ε n| ≤ 1 / (n : ℝ) ^ c

/-- A function is polynomially bounded. -/
def PolyBounded (q : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, |q n| ≤ (n : ℝ) ^ k

/-- A size function `s : ℕ → ℕ` is polynomially bounded. -/
def PolySize (s : ℕ → ℕ) : Prop := PolyBounded (fun n => (s n : ℝ))

lemma Negligible.mono {ε δ : ℕ → ℝ} (hε : Negligible ε) (h : ∀ᶠ n in atTop, |δ n| ≤ |ε n|) :
    Negligible δ := fun c => (hε c).mp (h.mono fun _ h1 h2 => h1.trans h2)

lemma Negligible.zero : Negligible (fun _ => 0) := fun _ =>
  Filter.Eventually.of_forall fun _ => by simp

lemma Negligible.mul_poly {ε q : ℕ → ℝ} (hε : Negligible ε) (hq : PolyBounded q) :
    Negligible (fun n => q n * ε n) := by
  obtain ⟨k, hk⟩ := hq
  intro c
  filter_upwards [hε (c + k), hk, eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hpos : 0 < (n : ℝ) ^ (c + k) := by positivity
  rw [abs_mul]
  calc |q n| * |ε n| ≤ (n : ℝ) ^ k * (1 / (n : ℝ) ^ (c + k)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = 1 / (n : ℝ) ^ c := by
        rw [pow_add]; field_simp

lemma PolyBounded.const (C : ℝ) : PolyBounded (fun _ => C) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil |C|)] with n hn
  rw [pow_one]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hn)

lemma Negligible.const_mul {ε : ℕ → ℝ} (hε : Negligible ε) (C : ℝ) :
    Negligible (fun n => C * ε n) := hε.mul_poly (PolyBounded.const C)

lemma Negligible.add {ε δ : ℕ → ℝ} (hε : Negligible ε) (hδ : Negligible δ) :
    Negligible (fun n => ε n + δ n) := by
  intro c
  filter_upwards [hε (c + 1), hδ (c + 1), eventually_ge_atTop 2] with n h1 h2 h3
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h3
  have hpos : 0 < (n : ℝ) ^ c := by positivity
  calc |ε n + δ n| ≤ |ε n| + |δ n| := abs_add_le _ _
    _ ≤ 1 / (n : ℝ) ^ (c + 1) + 1 / (n : ℝ) ^ (c + 1) := add_le_add h1 h2
    _ = 2 / n * (1 / (n : ℝ) ^ c) := by rw [pow_succ]; field_simp; ring
    _ ≤ 1 * (1 / (n : ℝ) ^ c) := by
        gcongr; rw [div_le_one (by linarith)]; exact hn
    _ = _ := one_mul _

/-- Negligible functions tend to zero. -/
lemma Negligible.tendsto_zero {ε : ℕ → ℝ} (hε : Negligible ε) : Tendsto ε atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 1) atTop (nhds 0) := by
    simp only [pow_one]; exact tendsto_one_div_atTop_nhds_zero_nat
  exact squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) (hε 1) h1

lemma PolySize.add {s t : ℕ → ℕ} (hs : PolySize s) (ht : PolySize t) :
    PolySize (fun n => s n + t n) := by
  obtain ⟨k, hk⟩ := hs; obtain ⟨l, hl⟩ := ht
  refine ⟨k + l + 1, ?_⟩
  filter_upwards [hk, hl, eventually_ge_atTop 2] with n h1 h2 h3
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h3
  simp only [Nat.cast_add, Nat.cast_nonneg, abs_of_nonneg] at h1 h2 ⊢
  rw [abs_of_nonneg (by positivity)]
  have e1 : (n : ℝ) ^ k ≤ (n : ℝ) ^ (k + l) := pow_le_pow_right₀ (by linarith) (by omega)
  have e2 : (n : ℝ) ^ l ≤ (n : ℝ) ^ (k + l) := pow_le_pow_right₀ (by linarith) (by omega)
  have : (n : ℝ) ^ (k + l + 1) = (n : ℝ) ^ (k + l) * n := pow_succ _ _
  have : 0 < (n : ℝ) ^ (k + l) := by positivity
  nlinarith

/-! ### Uniform and product laws -/

/-- The uniform law on a finite type. -/
noncomputable def unif (α : Type*) [Fintype α] : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)

lemma unif_isProb [Nonempty α] : IsProb (unif α) :=
  ⟨fun _ => by unfold unif; positivity, by
    simp [unif, Finset.card_univ]⟩

/-- Independent product of two laws. -/
def prodLaw (P : α → ℝ) (Q : β → ℝ) : α × β → ℝ := fun z => P z.1 * Q z.2

lemma prodLaw_isProb {P : α → ℝ} {Q : β → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    IsProb (prodLaw P Q) :=
  ⟨fun z => mul_nonneg (hP.nonneg _) (hQ.nonneg _), by
    rw [Fintype.sum_prod_type]; simp [prodLaw, ← mul_sum, hP.sum_one, hQ.sum_one]⟩

lemma expect_prodLaw (P : α → ℝ) (Q : β → ℝ) (f : α × β → ℝ) :
    expect (prodLaw P Q) f = ∑ a, P a * ∑ b, Q b * f (a, b) := by
  unfold expect prodLaw
  rw [Fintype.sum_prod_type]
  simp_rw [mul_sum, mul_assoc]

/-- Tensoring both laws with the same independent law leaves KL unchanged. -/
lemma KL_prodLaw_left {U : α → ℝ} (hU : IsProb U) (P Q : β → ℝ) :
    KL (prodLaw U P) (prodLaw U Q) = KL P Q := by
  unfold KL prodLaw
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ b, U a * P b * Real.log (U a * P b / (U a * Q b)) =
      U a * ∑ b, P b * Real.log (P b / Q b) := by
    intro a
    rcases (hU.nonneg a).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      rw [mul_div_mul_left _ _ h.ne']; ring
  simp_rw [this, ← sum_mul, hU.sum_one, one_mul]

/-- Tensoring both laws with the same independent law leaves TV unchanged. -/
lemma TV_prodLaw_left {U : α → ℝ} (hU : IsProb U) (P Q : β → ℝ) :
    TV (prodLaw U P) (prodLaw U Q) = TV P Q := by
  unfold TV prodLaw
  rw [Fintype.sum_prod_type]
  congr 1
  have : ∀ a, ∑ b, |U a * P b - U a * Q b| = U a * ∑ b, |P b - Q b| := by
    intro a; rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (hU.nonneg a)]
  simp_rw [this, ← sum_mul, hU.sum_one, one_mul]

/-! ### Independent records and the hybrid argument (Proposition `prop:many`) -/

/-- Law of `q` independent records, the `k`-th record having law `w k`. -/
def piLaw {q : ℕ} (w : Fin q → α → ℝ) : (Fin q → α) → ℝ := fun x => ∏ k, w k (x k)

/-- `q` independent copies of one law. -/
def iidLaw (q : ℕ) (P : α → ℝ) : (Fin q → α) → ℝ := piLaw (fun _ => P)

lemma sum_piLaw {q : ℕ} (w : Fin q → α → ℝ) : ∑ x, piLaw w x = ∏ k, ∑ a, w k a := by
  unfold piLaw; rw [Fintype.prod_sum]

lemma piLaw_isProb {q : ℕ} {w : Fin q → α → ℝ} (hw : ∀ k, IsProb (w k)) : IsProb (piLaw w) :=
  ⟨fun x => prod_nonneg fun k _ => (hw k).nonneg _, by
    rw [sum_piLaw]; simp [(hw _).sum_one]⟩

/-- The single-record test used for the `i`-th hybrid transition: the record under test is
placed in position `i`, and the other records are sampled independently from `w`. -/
noncomputable def embedTest [DecidableEq α] {q : ℕ} (i : Fin q) (w : Fin q → α → ℝ)
    (A : (Fin q → α) → ℝ) : α → ℝ :=
  fun r => ∑ y : {k // k ≠ i} → α, (∏ k : {k // k ≠ i}, w k (y k)) *
    A ((Equiv.piSplitAt i _).symm (r, y))

omit [Fintype α] in
lemma piSplitAt_symm_self [DecidableEq α] {q : ℕ} (i : Fin q) (r : α) (y : {k // k ≠ i} → α) :
    (Equiv.piSplitAt i (fun _ => α)).symm (r, y) i = r := by
  simp [Equiv.piSplitAt_symm_apply]

omit [Fintype α] in
lemma piSplitAt_symm_ne [DecidableEq α] {q : ℕ} (i : Fin q) (r : α) (y : {k // k ≠ i} → α)
    (k : {k // k ≠ i}) : (Equiv.piSplitAt i (fun _ => α)).symm (r, y) k = y k := by
  simp [Equiv.piSplitAt_symm_apply, k.2]

lemma expect_piLaw_split [DecidableEq α] {q : ℕ} (i : Fin q) (w : Fin q → α → ℝ)
    (A : (Fin q → α) → ℝ) :
    expect (piLaw w) A = ∑ r, w i r * embedTest i w A r := by
  unfold expect piLaw embedTest
  rw [← (Equiv.piSplitAt i (fun _ => α)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [piSplitAt_symm_self, piSplitAt_symm_ne]
  ring

lemma embedTest_isTest [DecidableEq α] {q : ℕ} (i : Fin q) {w : Fin q → α → ℝ}
    (hw : ∀ k, IsProb (w k)) {A : (Fin q → α) → ℝ} (hA : IsTest A) :
    IsTest (embedTest i w A) := by
  have hsum : ∑ y : {k // k ≠ i} → α, ∏ k : {k // k ≠ i}, w k (y k) = 1 := by
    rw [← Fintype.prod_sum (f := fun (k : {k // k ≠ i}) a => w k a)]
    simp [(hw _).sum_one]
  have hnn : ∀ y : {k // k ≠ i} → α, 0 ≤ ∏ k : {k // k ≠ i}, w k (y k) :=
    fun y => prod_nonneg fun k _ => (hw k).nonneg _
  intro r
  unfold embedTest
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (hnn y) (hA _).1
  · calc _ ≤ ∑ y : {k // k ≠ i} → α, (∏ k : {k // k ≠ i}, w k (y k)) * 1 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hA _).2 (hnn y)
      _ = 1 := by simp [hsum]

/-- Hybrid weights: the first `j` records follow `Q`, the remaining ones follow `P`. -/
def hybridW {q : ℕ} (j : ℕ) (P Q : α → ℝ) : Fin q → α → ℝ :=
  fun k => if (k : ℕ) < j then Q else P

/-- **Hybrid inequality** for independent records: the advantage of a test on `q` records is
at most the sum of the advantages of the `q` single-record embedded tests. -/
theorem adv_iid_le_sum [DecidableEq α] {q : ℕ} (P Q : α → ℝ) (A : (Fin q → α) → ℝ) :
    adv (iidLaw q P) (iidLaw q Q) A ≤
      ∑ i : Fin q, adv P Q (embedTest i (hybridW i P Q) A) := by
  set H : ℕ → ℝ := fun j => expect (piLaw (hybridW (q := q) j P Q)) A
  have h0 : H 0 = expect (iidLaw q P) A := by
    simp only [H, iidLaw]
    rw [show hybridW (q := q) 0 P Q = fun _ => P from funext fun k => by simp [hybridW]]
  have hq : H q = expect (iidLaw q Q) A := by
    simp only [H, iidLaw]
    rw [show hybridW (q := q) q P Q = fun _ => Q from funext fun k => by simp [hybridW, k.isLt]]
  have hstep : ∀ i : Fin q, H i - H (i + 1) =
      expect P (embedTest i (hybridW i P Q) A) - expect Q (embedTest i (hybridW i P Q) A) := by
    intro i
    have e : embedTest i (hybridW (q := q) (i + 1) P Q) A = embedTest i (hybridW i P Q) A := by
      funext r; unfold embedTest; refine sum_congr rfl fun y _ => ?_
      congr 1; refine prod_congr rfl fun k _ => ?_
      have : (k : ℕ) ≠ i := fun h => k.2 (Fin.ext h)
      have hk : ((k : ℕ) < i + 1 ↔ (k : ℕ) < i) := by omega
      simp only [hybridW, hk]
    simp only [H]
    rw [expect_piLaw_split i, expect_piLaw_split i, e]
    simp [hybridW, expect]
  unfold adv
  rw [← h0, ← hq]
  have tel : H 0 - H q = ∑ i : Fin q, (H i - H (i + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => H i - H (i + 1)), ← neg_sub, ← sum_range_sub H q]
    simp
  rw [tel]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [hstep]

/-- **Proposition `prop:many`** (abstract form): if every embedded single-record test of a
size-`s` test on `q` records lies in the single-record class `T₁` and that class has advantage
at most `b`, then the `q`-record advantage is at most `q b`. -/
theorem advLE_iid [DecidableEq α] {q : ℕ} {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q)
    (Tq : Set ((Fin q → α) → ℝ)) (T₁ : Set (α → ℝ)) {b : ℝ} (hb : AdvLE T₁ P Q b)
    (hclos : ∀ A ∈ Tq, ∀ i : Fin q, embedTest i (hybridW i P Q) A ∈ T₁) :
    AdvLE Tq (iidLaw q P) (iidLaw q Q) (q * b) := by
  intro A hA hAt
  have hw : ∀ (i : Fin q) k, IsProb (hybridW (q := q) i P Q k) := fun i k => by
    unfold hybridW; split_ifs <;> assumption
  refine (adv_iid_le_sum P Q A).trans ?_
  calc ∑ i : Fin q, adv P Q (embedTest i (hybridW i P Q) A) ≤ ∑ _i : Fin q, b :=
        sum_le_sum fun i _ => hb _ (hclos A hA i) (embedTest_isTest i (hw i) hAt)
    _ = q * b := by simp

/-- The statistical evidence of independent records adds up: `D(P^{⊗q}‖Q^{⊗q}) = q D(P‖Q)`. -/
theorem KL_iidLaw {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : AbsCont P Q) (q : ℕ) :
    KL (iidLaw q P) (iidLaw q Q) = q * KL P Q := by
  induction q with
  | zero => simp [KL, iidLaw, piLaw]
  | succ q ih =>
    -- split off the first record
    have e : ∀ (R : α → ℝ), iidLaw (q + 1) R =
        fun x => R (x 0) * iidLaw q R (Fin.tail x) := by
      intro R; funext x; simp [iidLaw, piLaw, Fin.prod_univ_succ, Fin.tail]
    have hPq : IsProb (iidLaw q P) := piLaw_isProb fun _ => hP
    have key : KL (iidLaw (q + 1) P) (iidLaw (q + 1) Q) =
        KL (prodLaw P (iidLaw q P)) (prodLaw Q (iidLaw q Q)) := by
      rw [e, e]
      unfold KL
      rw [← (Fin.consEquiv (fun _ : Fin (q + 1) => α)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv, prodLaw, Fintype.sum_prod_type]
    rw [key]
    unfold KL prodLaw
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a b, P a * iidLaw q P b * Real.log (P a * iidLaw q P b / (Q a * iidLaw q Q b))
        = iidLaw q P b * (P a * Real.log (P a / Q a)) +
          P a * (iidLaw q P b * Real.log (iidLaw q P b / iidLaw q Q b)) := by
      intro a b
      rcases (hP.nonneg a).eq_or_lt with h | h
      · rw [← h]; simp
      rcases (hPq.nonneg b).eq_or_lt with h' | h'
      · rw [← h']; simp
      have hq : 0 < Q a := lt_of_le_of_ne (hQ.nonneg a) (fun h0 => h.ne' (hPQ a h0.symm))
      have hqb : 0 < iidLaw q Q b := by
        refine lt_of_le_of_ne ((piLaw_isProb (w := fun _ => Q) (fun _ => hQ)).nonneg b)
          (fun h1 => ?_)
        have h1' : ∏ k, Q (b k) = 0 := h1.symm
        obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.mp h1'
        have : iidLaw q P b = 0 := show ∏ k, P (b k) = 0 from prod_eq_zero (mem_univ k) (hPQ _ hk)
        exact h'.ne' this
      rw [show P a * iidLaw q P b / (Q a * iidLaw q Q b) =
        (P a / Q a) * (iidLaw q P b / iidLaw q Q b) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [hP.sum_one, hPq.sum_one]
    unfold KL at ih
    rw [ih]; simp only [one_mul]; push_cast; ring

end Arrow

end ComputationPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Universal
    ════════════════════════════════════════════════════════════════════ -/

section UniversalPart

/-!
# Section 4: a universal construction using one hard-core bit

* The encoder `E(s,x) = (F(s), θ^{h(s)} x)` and the public reversal `τ(y,z) = (y, θ z)`.
* Lemma `lem:equivariant`: `E` is a bijection, `E ∘ θ̃ = τ ∘ E`, and `Q = τ_* P`.
* Theorem `thm:universal`: KL and TV are preserved (Eqs. (preservekl), (preservetv)) and every
  test in the observer class has advantage at most `2 ε_hc` (Eq. (mainsecurity)), via an
  explicit reduction to the decisional hard-core assumption (Eq. (hardcore)).
* The asymptotic form (negligible advantage for every polynomial size).
* The information-theoretic remark: the mutual information between the orientation label and
  the record is at most `log 2`.
* Eq. (compdpi): efficient post-processing.
* Proposition `prop:clean`: a clean reversible encoder would invert the permutation.
-/


open Finset Real Filter

namespace Arrow

variable {D X : Type*} [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X]

/-- `θ^b` for a bit `b` (`θ^0 = id`, `θ^1 = θ`). -/
def thetaPow (θ : X → X) (b : Bool) : X → X := if b then θ else id

omit [Fintype X] [DecidableEq X] in
lemma thetaPow_comm (θ : X → X) (b : Bool) (x : X) : thetaPow θ b (θ x) = θ (thetaPow θ b x) := by
  cases b <;> rfl

omit [Fintype X] [DecidableEq X] in
lemma thetaPow_involutive {θ : X → X} (hθ : Function.Involutive θ) (b : Bool) :
    Function.Involutive (thetaPow θ b) := by
  cases b
  · exact fun x => rfl
  · exact hθ

/-- The one-bit encoder `E(s,x) = (F(s), θ^{h(s)} x)` (Eq. (encoder)). -/
def encoder (F : D ≃ D) (h : D → Bool) (θ : X → X) : D × X → D × X :=
  fun sx => (F sx.1, thetaPow θ (h sx.1) sx.2)

/-- The public reversal on records `τ(y,z) = (y, θ z)` (Eq. (encoder)). -/
def recRev (θ : X → X) : D × X → D × X := fun yz => (yz.1, θ yz.2)

/-- The physical (raw) reversal `θ̃(s,x) = (s, θ x)`; the seed is time-even. -/
def rawRev (θ : X → X) : D × X → D × X := fun sx => (sx.1, θ sx.2)

omit [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X] in
/-- **Lemma `lem:equivariant` (commutation)**: `E ∘ θ̃ = τ ∘ E`. -/
theorem encoder_comm (F : D ≃ D) (h : D → Bool) (θ : X → X) (sx : D × X) :
    encoder F h θ (rawRev θ sx) = recRev θ (encoder F h θ sx) := by
  simp [encoder, rawRev, recRev, thetaPow_comm]

/-- The encoder is a bijection (Lemma `lem:equivariant`); its inverse is a mathematical
operation, not a promised efficient algorithm. -/
def encoderEquiv (F : D ≃ D) (h : D → Bool) (θ : X → X) (hθ : Function.Involutive θ) :
    D × X ≃ D × X where
  toFun := encoder F h θ
  invFun yz := (F.symm yz.1, thetaPow θ (h (F.symm yz.1)) yz.2)
  left_inv sx := by
    simp [encoder, thetaPow_involutive hθ _ sx.2]
  right_inv yz := by
    simp [encoder, thetaPow_involutive hθ _ yz.2]

omit [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X] in
lemma encoder_bijective (F : D ≃ D) (h : D → Bool) (θ : X → X) (hθ : Function.Involutive θ) :
    Function.Bijective (encoder F h θ) := (encoderEquiv F h θ hθ).bijective

/-- The encoded record law `E_*(U_d ⊗ P⁰)`. -/
noncomputable def encLaw (F : D ≃ D) (h : D → Bool) (θ : X → X) (P0 : X → ℝ) : D × X → ℝ :=
  push (encoder F h θ) (prodLaw (unif D) P0)

/-- **Lemma `lem:equivariant` (consequence)**: `Q = τ_* P`, i.e. the encoded reversed law is the
forward encoded law composed with the public reversal. -/
theorem encLaw_reverse (F : D ≃ D) (h : D → Bool) {θ : X → X} (hθ : Function.Involutive θ)
    (P0 : X → ℝ) :
    encLaw F h θ (fun x => P0 (θ x)) = fun r => encLaw F h θ P0 (recRev θ r) := by
  funext r
  have e1 : encoder F h θ = encoderEquiv F h θ hθ := rfl
  unfold encLaw
  rw [e1, push_equiv, push_equiv]
  have key : (encoderEquiv F h θ hθ).symm (recRev θ r) =
      rawRev θ ((encoderEquiv F h θ hθ).symm r) := by
    apply (encoderEquiv F h θ hθ).injective
    rw [Equiv.apply_symm_apply]
    change recRev θ r = encoder F h θ (rawRev θ ((encoderEquiv F h θ hθ).symm r))
    rw [encoder_comm]
    change recRev θ r = recRev θ ((encoderEquiv F h θ hθ) ((encoderEquiv F h θ hθ).symm r))
    rw [Equiv.apply_symm_apply]
  beta_reduce
  rw [key]
  rfl

lemma encLaw_isProb [Nonempty D] (F : D ≃ D) (h : D → Bool) (θ : X → X) {P0 : X → ℝ}
    (hP0 : IsProb P0) : IsProb (encLaw F h θ P0) :=
  (prodLaw_isProb unif_isProb hP0).push _

/-! ### The hard-core experiment and the reduction -/

/-- The real hard-core experiment `(F(S), h(S))`, `S` uniform. -/
noncomputable def hcReal (F : D ≃ D) (h : D → Bool) : D × Bool → ℝ :=
  push (fun s => (F s, h s)) (unif D)

/-- The ideal hard-core experiment `(F(S), B)`, `B` an independent fair bit. -/
noncomputable def hcIdeal (F : D ≃ D) : D × Bool → ℝ :=
  push (fun sb : D × Bool => (F sb.1, sb.2)) (prodLaw (unif D) (unif Bool))

/-- The reduction used in Theorem `thm:universal`: given a challenge `(y, b)`, sample
`X ∼ P⁰` and feed `(y, θ^b X)` to the record distinguisher. -/
def redTest (θ : X → X) (P0 : X → ℝ) (A : D × X → ℝ) : D × Bool → ℝ :=
  fun yb => ∑ x, P0 x * A (yb.1, thetaPow θ yb.2 x)

omit [DecidableEq D] [Fintype D] [DecidableEq X] in
lemma redTest_isTest (θ : X → X) {P0 : X → ℝ} (hP0 : IsProb P0) {A : D × X → ℝ}
    (hA : IsTest A) : IsTest (redTest θ P0 A) := by
  intro yb
  unfold redTest
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (hP0.nonneg x) (hA _).1
  · calc _ ≤ ∑ x, P0 x * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hA _).2
          (hP0.nonneg x)
      _ = 1 := by simp [hP0.sum_one]

lemma expect_hcReal_redTest (F : D ≃ D) (h : D → Bool) (θ : X → X) (P0 : X → ℝ)
    (A : D × X → ℝ) :
    expect (hcReal F h) (redTest θ P0 A) = expect (encLaw F h θ P0) A := by
  unfold hcReal encLaw
  rw [expect_push, expect_push, expect_prodLaw]
  unfold expect redTest encoder
  rfl

omit [DecidableEq X] in
lemma expect_hcIdeal_redTest (F : D ≃ D) {θ : X → X} (hθ : Function.Involutive θ)
    (P0 : X → ℝ) (A : D × X → ℝ) :
    expect (hcIdeal F) (redTest θ P0 A) = expect (hcIdeal F) (redTest θ (fun x => P0 (θ x)) A) := by
  unfold hcIdeal
  rw [expect_push, expect_push, expect_prodLaw, expect_prodLaw]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  simp only [Fintype.sum_bool, redTest, thetaPow, if_true, Bool.false_eq_true, if_false, id]
  have e1 : ∑ x, P0 (θ x) * A (F s, θ x) = ∑ x, P0 x * A (F s, x) :=
    Fintype.sum_equiv (Function.Involutive.toPerm θ hθ) _ _ (fun x => by simp)
  have e2 : ∑ x, P0 (θ x) * A (F s, x) = ∑ x, P0 x * A (F s, θ x) :=
    Fintype.sum_equiv (Function.Involutive.toPerm θ hθ) _ _ (fun x => by simp [hθ x])
  rw [e1, e2]
  simp only [unif]
  ring

/-- **Theorem `thm:universal` (information-preserving computational concealment).**

For any finite raw law `P⁰` and involution `θ`, with `Q⁰ = θ_* P⁰`, the encoded laws
`P = E_*(U ⊗ P⁰)`, `Q = E_*(U ⊗ Q⁰)` satisfy
* `D(P‖Q) = D(P⁰‖Q⁰)` (Eq. (preservekl)),
* `TV(P,Q) = TV(P⁰,Q⁰)` (Eq. (preservetv)),
* if every hard-core test of the class `TH` has advantage at most `e` and the reductions of
  the tests of the record class `TR` (sampling `X ∼ P⁰` or `X ∼ Q⁰`, applying `θ^b`) lie in
  `TH`, then every test of `TR` has advantage at most `2e` (Eq. (mainsecurity)). -/
theorem universal_concealment [Nonempty D] (F : D ≃ D) (h : D → Bool) {θ : X → X}
    (hθ : Function.Involutive θ) {P0 : X → ℝ} (hP0 : IsProb P0) :
    KL (encLaw F h θ P0) (encLaw F h θ (fun x => P0 (θ x))) = KL P0 (fun x => P0 (θ x)) ∧
    TV (encLaw F h θ P0) (encLaw F h θ (fun x => P0 (θ x))) = TV P0 (fun x => P0 (θ x)) ∧
    ∀ (TR : Set (D × X → ℝ)) (TH : Set (D × Bool → ℝ)) (e : ℝ),
      AdvLE TH (hcReal F h) (hcIdeal F) e →
      (∀ A ∈ TR, redTest θ P0 A ∈ TH ∧ redTest θ (fun x => P0 (θ x)) A ∈ TH) →
      AdvLE TR (encLaw F h θ P0) (encLaw F h θ (fun x => P0 (θ x))) (2 * e) := by
  have hE : encoder F h θ = encoderEquiv F h θ hθ := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold encLaw; rw [hE, KL_push_equiv, KL_prodLaw_left unif_isProb]
  · unfold encLaw; rw [hE, TV_push_equiv, TV_prodLaw_left unif_isProb]
  · intro TR TH e hhc hred A hA hAt
    have hQ0 : IsProb (fun x => P0 (θ x)) :=
      ⟨fun x => hP0.nonneg _, by
        rw [Fintype.sum_equiv (Function.Involutive.toPerm θ hθ) (fun x => P0 (θ x)) P0
          (fun x => rfl), hP0.sum_one]⟩
    have h1 := hhc _ (hred A hA).1 (redTest_isTest θ hP0 hAt)
    have h2 := hhc _ (hred A hA).2 (redTest_isTest θ hQ0 hAt)
    unfold adv at *
    rw [expect_hcReal_redTest] at h1 h2
    rw [expect_hcIdeal_redTest F hθ P0 A] at h1
    have := abs_sub_le (expect (encLaw F h θ P0) A)
      (expect (hcIdeal F) (redTest θ (fun x => P0 (θ x)) A))
      (expect (encLaw F h θ (fun x => P0 (θ x))) A)
    rw [abs_sub_comm (expect (hcIdeal F) _) _] at this
    linarith

/-! ### Asymptotic form -/

/-- **Decisional hard-core assumption** (Eq. (hardcore)) for a family of permutations
`F n` of finite seed spaces `D n` with predicates `h n`, against the observer classes
`TH n s` (randomised circuits of size `≤ s`): for every polynomial size bound `s(n)`, the
advantage `ε_hc(n, s(n))` is negligible. This is an unproved cryptographic assumption
(implied by nonuniformly secure one-way permutations via Goldreich–Levin). -/
def HardCoreAssumption (D : ℕ → Type*) [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (F : ∀ n, D n ≃ D n) (h : ∀ n, D n → Bool) (TH : ∀ n, ℕ → Set (D n × Bool → ℝ)) : Prop :=
  ∀ s : ℕ → ℕ, PolySize s → ∃ ε : ℕ → ℝ, Negligible ε ∧
    ∀ n, AdvLE (TH n (s n)) (hcReal (F n) (h n)) (hcIdeal (F n)) (ε n)

/-- **Theorem `thm:universal`, asymptotic form**: under the hard-core assumption, and the
complexity-theoretic closure property that the reduction (efficient sampling of `P⁰`,
reversal, composition) costs at most a polynomial `c(n)` extra gates, every polynomial-size
observer has negligible advantage on the encoded records. -/
theorem universal_concealment_asymptotic (D : ℕ → Type*) [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] (F : ∀ n, D n ≃ D n) (h : ∀ n, D n → Bool)
    (TH : ∀ n, ℕ → Set (D n × Bool → ℝ)) (hhc : HardCoreAssumption D F h TH)
    (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (θ : ∀ n, X n → X n) (hθ : ∀ n, Function.Involutive (θ n))
    (P0 : ∀ n, X n → ℝ) (hP0 : ∀ n, IsProb (P0 n))
    (TR : ∀ n, ℕ → Set (D n × X n → ℝ)) (c : ℕ → ℕ) (hc : PolySize c)
    (hred : ∀ n s, ∀ A ∈ TR n s, redTest (θ n) (P0 n) A ∈ TH n (s + c n) ∧
      redTest (θ n) (fun x => P0 n (θ n x)) A ∈ TH n (s + c n))
    (s : ℕ → ℕ) (hs : PolySize s) :
    ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ n, AdvLE (TR n (s n))
      (encLaw (F n) (h n) (θ n) (P0 n)) (encLaw (F n) (h n) (θ n) (fun x => P0 n (θ n x)))
      (ε n) := by
  obtain ⟨ε, hε, hbound⟩ := hhc (fun n => s n + c n) (hs.add hc)
  refine ⟨fun n => 2 * ε n, hε.const_mul 2, fun n => ?_⟩
  exact ((universal_concealment (F n) (h n) (hθ n) (hP0 n)).2.2 (TR n (s n))
    (TH n (s n + c n)) (ε n) (hbound n) (fun A hA => hred n (s n) A hA))

/-! ### Information-theoretic remark: one hidden bit suffices -/

/-- Mutual information between a uniformly distributed orientation label and the record:
`I = ½ D(P‖M) + ½ D(Q‖M)` with `M = (P+Q)/2`. -/
noncomputable def labelInfo {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2) * KL P (fun x => (P x + Q x) / 2) + (1 / 2) * KL Q (fun x => (P x + Q x) / 2)

/-- The orientation hypothesis is a single binary variable: its mutual information with the
record is at most `log 2`, however large the relative entropy `D(P‖Q)` is. -/
theorem labelInfo_le_log_two {α : Type*} [Fintype α] {P Q : α → ℝ} (hP : IsProb P)
    (hQ : IsProb Q) : labelInfo P Q ≤ Real.log 2 := by
  have key : ∀ (R S : α → ℝ), IsProb R → IsProb S →
      KL R (fun x => (R x + S x) / 2) ≤ Real.log 2 := by
    intro R S hR hS
    calc KL R (fun x => (R x + S x) / 2) ≤ ∑ x, R x * Real.log 2 := by
          refine sum_le_sum fun x _ => ?_
          rcases (hR.nonneg x).eq_or_lt with h | h
          · rw [← h]; simp
          · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by
              have := hS.nonneg x; positivity) ?_) h.le
            rw [div_le_iff₀ (by have := hS.nonneg x; positivity)]
            nlinarith [hS.nonneg x]
      _ = Real.log 2 := by rw [← sum_mul, hR.sum_one, one_mul]
  have h1 := key P Q hP hQ
  have h2 := key Q P hQ hP
  have e : (fun x => (Q x + P x) / 2) = (fun x => (P x + Q x) / 2) := by
    funext x; ring
  rw [e] at h2
  unfold labelInfo
  linarith

/-! ### Efficient post-processing, Eq. (compdpi) -/

/-- **Eq. (compdpi)**: if a hypothesis-independent randomised post-processing channel `K`,
composed with any test of the class `T'`, yields a test of the class `T`
(circuit composition costs `c` gates), then `Adv_{T'}(K_*P, K_*Q) ≤ Adv_T(P,Q)`. -/
theorem advLE_chan {α β : Type*} [Fintype α] [Fintype β] {K : α → β → ℝ} (hK : IsChannel K)
    (P Q : α → ℝ) (T : Set (α → ℝ)) (T' : Set (β → ℝ)) {b : ℝ} (hb : AdvLE T P Q b)
    (hclos : ∀ A ∈ T', (fun x => ∑ y, K x y * A y) ∈ T) :
    AdvLE T' (chan K P) (chan K Q) b := by
  intro A hA hAt
  have ht : IsTest (fun x => ∑ y, K x y * A y) := by
    intro x
    constructor
    · exact sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (hAt y).1
    · calc _ ≤ ∑ y, K x y * 1 := sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hAt y).2 (hK.nonneg x y)
        _ = 1 := by simp [hK.sum_one]
  unfold adv
  rw [expect_chan, expect_chan]
  exact hb _ (hclos A hA) ht

/-! ### Proposition `prop:clean`: no clean polynomial reversible encoder -/

omit [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X] in
/-- **Proposition `prop:clean` (logical core).** Suppose a reversible map `R` on
seed × payload × work bits realises `(s, j, 0) ↦ (E(s,j), 0)` for every input, where the first
component of `E(s,j)` is `G(s)` for a permutation `G`. Then running `R` backwards on
`(y, z, 0)` for an *arbitrary* payload `z` returns the seed `G⁻¹(y)`. Since reversing a
reversible circuit preserves its size, a polynomial-size clean encoder would give a
polynomial-size inverse of `G`. -/
theorem clean_encoder_inverts {W : Type*} (G : D ≃ D) (E : D × X ≃ D × X)
    (hE : ∀ sx, (E sx).1 = G sx.1) (R : D × X × W ≃ D × X × W) (w0 : W)
    (hR : ∀ s j, R (s, j, w0) = ((E (s, j)).1, (E (s, j)).2, w0)) (y : D) (z : X) :
    (R.symm (y, z, w0)).1 = G.symm y := by
  set sx := E.symm (y, z)
  have h1 : R (sx.1, sx.2, w0) = (y, z, w0) := by
    rw [hR]; simp [sx]
  have h2 : R.symm (y, z, w0) = (sx.1, sx.2, w0) := by
    rw [← h1, Equiv.symm_apply_apply]
  rw [h2]
  have : G sx.1 = y := by rw [← hE]; simp [sx]
  rw [← this, Equiv.symm_apply_apply]

omit [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X] in
/-- **Proposition `prop:clean`** for the one-bit encoder: the backwards circuit inverts `F`. -/
theorem clean_onebit_inverts {W : Type*} (F : D ≃ D) (h : D → Bool) {θ : X → X}
    (hθ : Function.Involutive θ) (R : D × X × W ≃ D × X × W) (w0 : W)
    (hR : ∀ s j, R (s, j, w0) = ((encoder F h θ (s, j)).1, (encoder F h θ (s, j)).2, w0))
    (y : D) (z : X) : (R.symm (y, z, w0)).1 = F.symm y :=
  clean_encoder_inverts F (encoderEquiv F h θ hθ) (fun _ => rfl) R w0 hR y z

omit [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X] in
/-- **Proposition `prop:clean`** for an encoder whose endpoint is `F^ℓ(s)` (the causal
encoder): the backwards circuit followed by `ℓ - 1` forward applications of `F` inverts `F`. -/
theorem clean_iterate_inverts {W : Type*} (F : D ≃ D) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (E : D × X ≃ D × X)
    (hE : ∀ sx, (E sx).1 = (F ^ ℓ) sx.1) (R : D × X × W ≃ D × X × W) (w0 : W)
    (hR : ∀ s j, R (s, j, w0) = ((E (s, j)).1, (E (s, j)).2, w0)) (y : D) (z : X) :
    (F ^ (ℓ - 1)) ((R.symm (y, z, w0)).1) = F.symm y := by
  rw [clean_encoder_inverts (F ^ ℓ) E hE R w0 hR y z]
  apply F.injective
  rw [Equiv.apply_symm_apply]
  change (F * F ^ (ℓ - 1)) ((F ^ ℓ).symm y) = y
  rw [← pow_succ', Nat.sub_add_cancel hℓ]
  exact Equiv.apply_symm_apply _ _

end Arrow

end UniversalPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Bernoulli
    ════════════════════════════════════════════════════════════════════ -/

section BernoulliPart

/-!
# Bernoulli direction strings (Section 5 and Appendix `app:binomial`)

Jump-direction strings of length `m` are functions `Fin m → Bool` (`true` = clockwise).
Under the forward fixed-count ring experiment the directions are i.i.d. `Ber(p)`
(`bernProd p m`); physical reversal is `θ_m(j₁,…,j_m) = (1-j_m,…,1-j₁)` (Eq. (jumpreversal)).

Main facts:
* `θ_m` is an involution and `(θ_m)_* Ber(p)^{⊗m} = Ber(1-p)^{⊗m}` (Eq. (bernoulli)).
* The count `K = |j|` is `Bin(m,p)` (Eq. (binpmf)); its moments and generating function
  (Eqs. (sigmamoments), (sigmamgf), (iftsecond)).
* `D(Ber(p)^{⊗m} ‖ Ber(1-p)^{⊗m}) = m d(p)` with `d(p) = (2p-1) log(p/(1-p))`.
* `TV = 1 - 2 e_m(p)` (Eqs. (ringtv), (bayes)).
* Chernoff/Hoeffding: `e_m(p) ≤ [2√(p(1-p))]^m ≤ e^{-2m(p-1/2)²}`
  (Eqs. (hoeffding), (chernoffsharp)).
-/


open Finset Real Filter

namespace Arrow

/-- Number of clockwise jumps `|j| = K`. -/
def ones {m : ℕ} (x : Fin m → Bool) : ℕ := ∑ i, (x i).toNat

/-- Raw path reversal of a jump-direction string, Eq. (jumpreversal):
`θ_m(j₁,…,j_m) = (1-j_m,…,1-j₁)`. -/
def jumpRev {m : ℕ} (x : Fin m → Bool) : Fin m → Bool := fun i => !(x (Fin.rev i))

lemma jumpRev_involutive (m : ℕ) : Function.Involutive (jumpRev (m := m)) := by
  intro x; funext i; simp [jumpRev]

/-- I.i.d. `Ber(p)` directions. -/
noncomputable def bernProd (p : ℝ) (m : ℕ) : (Fin m → Bool) → ℝ := iidLaw m (bern p)

lemma bernProd_isProb {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) : IsProb (bernProd p m) :=
  piLaw_isProb fun _ => bern_isProb h0 h1

lemma bern_not (p : ℝ) (b : Bool) : bern p (!b) = bern (1 - p) b := by
  cases b <;> simp [bern]

/-- Reversal maps the forward direction law to the reverse direction law:
`P⁰ ∘ θ_m = Ber(1-p)^{⊗m}`, i.e. `Q⁰_m = Ber(1-p)^{⊗m}` (Eq. (bernoulli)). -/
theorem bernProd_jumpRev (p : ℝ) (m : ℕ) (x : Fin m → Bool) :
    bernProd p m (jumpRev x) = bernProd (1 - p) m x := by
  unfold bernProd iidLaw piLaw jumpRev
  simp_rw [bern_not]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp)

lemma ones_jumpRev {m : ℕ} (x : Fin m → Bool) : ones (jumpRev x) + ones x = m := by
  unfold ones jumpRev
  rw [show ∑ i, (x i).toNat = ∑ i, (x (Fin.rev i)).toNat from
    (Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp)), ← sum_add_distrib]
  have : ∀ b : Bool, (!b).toNat + b.toNat = 1 := by decide
  simp [this]

lemma bernProd_eq (p : ℝ) {m : ℕ} (x : Fin m → Bool) :
    bernProd p m x = p ^ ones x * (1 - p) ^ (m - ones x) := by
  induction m with
  | zero => simp [bernProd, iidLaw, piLaw, ones]
  | succ m ih =>
    have h1 : bernProd p (m + 1) x = bern p (x 0) * bernProd p m (Fin.tail x) := by
      simp [bernProd, iidLaw, piLaw, Fin.prod_univ_succ, Fin.tail]
    have h2 : ones x = (x 0).toNat + ones (Fin.tail x) := by
      simp [ones, Fin.sum_univ_succ, Fin.tail]
    have hle : ones (Fin.tail x) ≤ m := by
      unfold ones
      calc ∑ i, (Fin.tail x i).toNat ≤ ∑ _i : Fin m, 1 :=
            sum_le_sum fun i _ => Bool.toNat_le _
        _ = m := by simp
    rw [h1, h2, ih]
    cases x 0
    · simp only [bern, Bool.false_eq_true, if_false, Bool.toNat_false, zero_add]
      rw [show m + 1 - ones (Fin.tail x) = (m - ones (Fin.tail x)) + 1 by omega, pow_succ]
      ring
    · simp only [bern, if_true, Bool.toNat_true]
      rw [show m + 1 - (1 + ones (Fin.tail x)) = m - ones (Fin.tail x) by omega, pow_add]
      ring

/-! ### Expectations of functions of the count -/

/-- `E_{K ∼ Bin(m,p)} f(K)`, computed on direction strings. -/
noncomputable def binExp (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, bernProd p m x * f (ones x)

lemma binExp_zero (p : ℝ) (f : ℕ → ℝ) : binExp p 0 f = f 0 := by
  simp [binExp, bernProd, iidLaw, piLaw, ones]

lemma binExp_succ (p : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    binExp p (m + 1) f = p * binExp p m (fun k => f (k + 1)) + (1 - p) * binExp p m f := by
  unfold binExp
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have hP : ∀ (b : Bool) (y : Fin m → Bool),
      bernProd p (m + 1) (Fin.cons b y) = bern p b * bernProd p m y := by
    intro b y; simp [bernProd, iidLaw, piLaw, Fin.prod_univ_succ]
  have hK : ∀ (b : Bool) (y : Fin m → Bool), ones (Fin.cons b y : Fin (m + 1) → Bool) =
      b.toNat + ones y := by
    intro b y; simp [ones, Fin.sum_univ_succ]
  simp only [hP, hK, bern, if_true, Bool.false_eq_true, if_false, Bool.toNat_true,
    Bool.toNat_false, zero_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun y _ => ?_; rw [add_comm 1]; ring
  · refine sum_congr rfl fun y _ => ?_; ring

lemma binExp_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    binExp p m (fun k => f k + g k) = binExp p m f + binExp p m g := by
  simp [binExp, mul_add, sum_add_distrib]

lemma binExp_const_mul (p : ℝ) (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    binExp p m (fun k => c * f k) = c * binExp p m f := by
  unfold binExp; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma binExp_one (p : ℝ) (m : ℕ) : binExp p m (fun _ => 1) = 1 := by
  induction m with
  | zero => simp [binExp_zero]
  | succ m ih => rw [binExp_succ, ih]; ring

lemma binExp_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, f k ≤ g k) : binExp p m f ≤ binExp p m g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) ((bernProd_isProb h0 h1 m).nonneg x)

/-- The binomial probability mass function. -/
noncomputable def binPmf (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

/-- The count is binomially distributed: `P(K = k) = C(m,k) p^k (1-p)^{m-k}` (Eq. (binpmf)). -/
theorem binExp_indicator (p : ℝ) (m k : ℕ) :
    binExp p m (fun j => if j = k then 1 else 0) = binPmf m p k := by
  induction m generalizing k with
  | zero =>
    rw [binExp_zero]; unfold binPmf
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  | succ m ih =>
    rw [binExp_succ]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have : binExp p m (fun j => if j + 1 = 0 then (1 : ℝ) else 0) = 0 := by
        simp [binExp]
      rw [this, ih]; simp [binPmf, pow_succ]; ring
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : (fun j => if j + 1 = k' + 1 then (1 : ℝ) else 0) = fun j => if j = k' then 1 else 0 :=
        by funext j; simp
      rw [e, ih, ih]
      unfold binPmf
      rw [Nat.choose_succ_succ', Nat.cast_add]
      rcases Nat.lt_or_ge m k' with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rcases hge.eq_or_lt with heq | hlt
        · subst heq; simp; ring
        · rw [show m + 1 - (k' + 1) = m - k' by omega, show m - k' = (m - (k' + 1)) + 1 by omega,
            pow_succ]
          ring

/-- Reversal symmetry of the binomial law, `b_{1-p}(k) = b_p(m-k)` (Eq. (binpmf)). -/
theorem binPmf_symm (m : ℕ) (p : ℝ) {k : ℕ} (hk : k ≤ m) :
    binPmf m (1 - p) k = binPmf m p (m - k) := by
  unfold binPmf
  rw [Nat.choose_symm hk, show m - (m - k) = k by omega, sub_sub_cancel]
  ring

/-- Generating function of the count: `E z^K = (1 - p + p z)^m`. -/
theorem binExp_pow (p z : ℝ) (m : ℕ) : binExp p m (fun k => z ^ k) = (1 - p + p * z) ^ m := by
  induction m with
  | zero => simp [binExp_zero]
  | succ m ih =>
    rw [binExp_succ, show (fun k : ℕ => z ^ (k + 1)) = fun k : ℕ => z * z ^ k by funext k; ring,
      binExp_const_mul, ih, pow_succ]; ring

lemma binExp_id (p : ℝ) (m : ℕ) : binExp p m (fun k => (k : ℝ)) = m * p := by
  induction m with
  | zero => simp [binExp_zero]
  | succ m ih =>
    rw [binExp_succ, show (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) = fun k : ℕ => (k : ℝ) + 1 by
      funext k; push_cast; ring, binExp_add, binExp_one, ih]; push_cast; ring

lemma binExp_sq (p : ℝ) (m : ℕ) :
    binExp p m (fun k => (k : ℝ) ^ 2) = m * p * (1 - p) + (m * p) ^ 2 := by
  induction m with
  | zero => simp [binExp_zero]
  | succ m ih =>
    rw [binExp_succ, show (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2) =
      fun k : ℕ => (k : ℝ) ^ 2 + (2 * (k : ℝ) + 1) by funext k; push_cast; ring, binExp_add,
      show (fun k : ℕ => 2 * (k : ℝ) + 1) = fun k : ℕ => 2 * (k : ℝ) + 1 * 1 by funext k; ring,
      binExp_add, binExp_const_mul, binExp_const_mul, binExp_one, binExp_id, ih]
    push_cast; ring

/-! ### Entropy production of the direction string -/

/-- Dimensionless affinity per jump `a = log(p/(1-p))`. -/
noncomputable def affinity (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- Divergence rate per jump `d(p) = (2p-1) log(p/(1-p))` (Eq. (drate)). -/
noncomputable def drate (p : ℝ) : ℝ := (2 * p - 1) * Real.log (p / (1 - p))

/-- The raw log-likelihood ratio (entropy production) of a direction string is
`σ = a (2K - m)` (Eq. (ringsigma) with `N = m`). -/
theorem llr_bernProd {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {m : ℕ} (x : Fin m → Bool) :
    llr (bernProd p m) (bernProd (1 - p) m) x = affinity p * (2 * (ones x : ℝ) - m) := by
  have hle : ones x ≤ m := by
    have := ones_jumpRev x; omega
  unfold llr affinity
  rw [bernProd_eq, bernProd_eq, sub_sub_cancel]
  have hq : 0 < 1 - p := by linarith
  rw [show p ^ ones x * (1 - p) ^ (m - ones x) / ((1 - p) ^ ones x * p ^ (m - ones x)) =
      (p / (1 - p)) ^ ones x / (p / (1 - p)) ^ (m - ones x) by
    rw [div_pow, div_pow]; field_simp]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub hle]
  ring

/-- Mean entropy production `E σ = m a (2p-1) = m d(p)` (Eq. (sigmamoments)). -/
theorem mean_sigma (p : ℝ) (m : ℕ) :
    binExp p m (fun k => affinity p * (2 * (k : ℝ) - m)) = m * drate p := by
  rw [show (fun k : ℕ => affinity p * (2 * (k : ℝ) - m)) =
    fun k : ℕ => (2 * affinity p) * (k : ℝ) + (-(affinity p * m)) * 1 by funext k; ring,
    binExp_add, binExp_const_mul, binExp_const_mul, binExp_id, binExp_one]
  unfold drate affinity; ring

/-- Variance of the entropy production `Var σ = 4 m a² p (1-p)` (Eq. (sigmamoments)). -/
theorem var_sigma (p : ℝ) (m : ℕ) :
    binExp p m (fun k => (affinity p * (2 * (k : ℝ) - m) - m * drate p) ^ 2) =
      4 * m * affinity p ^ 2 * p * (1 - p) := by
  have e : (fun k : ℕ => (affinity p * (2 * (k : ℝ) - m) - m * drate p) ^ 2) =
      fun k : ℕ => (4 * affinity p ^ 2) * (k : ℝ) ^ 2 +
        ((-(8 * affinity p ^ 2 * m * p)) * (k : ℝ) + (affinity p ^ 2 * m ^ 2 * (2 * p) ^ 2) * 1)
      := by
    funext k; unfold drate affinity; ring
  rw [e, binExp_add, binExp_add, binExp_const_mul, binExp_const_mul, binExp_const_mul,
    binExp_sq, binExp_id, binExp_one]
  ring

/-- Moment-generating function `E e^{tσ} = [(1-p)e^{-ta} + p e^{ta}]^m` (Eq. (sigmamgf)). -/
theorem mgf_sigma (p t : ℝ) (m : ℕ) :
    binExp p m (fun k => Real.exp (t * (affinity p * (2 * (k : ℝ) - m)))) =
      ((1 - p) * Real.exp (-t * affinity p) + p * Real.exp (t * affinity p)) ^ m := by
  have e : (fun k : ℕ => Real.exp (t * (affinity p * (2 * (k : ℝ) - m)))) =
      fun k : ℕ => Real.exp (-t * affinity p) ^ m * (Real.exp (2 * t * affinity p)) ^ k := by
    funext k
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [e, binExp_const_mul, binExp_pow, ← mul_pow]
  congr 1
  rw [show Real.exp (t * affinity p) = Real.exp (-t * affinity p) * Real.exp (2 * t * affinity p)
    by rw [← Real.exp_add]; ring_nf]
  ring

/-- At `t = -1` the bracket equals one: the integral fluctuation identity `E e^{-σ} = 1`
derived from the generating function (Appendix `app:binomial`). -/
theorem ift_from_mgf {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    binExp p m (fun k => Real.exp (-1 * (affinity p * (2 * (k : ℝ) - m)))) = 1 := by
  rw [mgf_sigma]
  have hq : 0 < 1 - p := by linarith
  have e1 : Real.exp (-(-1) * affinity p) = p / (1 - p) := by
    simp [affinity, Real.exp_log (div_pos h0 hq)]
  have e2 : Real.exp (-1 * affinity p) = (1 - p) / p := by
    rw [show -1 * affinity p = -affinity p by ring, Real.exp_neg]
    simp [affinity, Real.exp_log (div_pos h0 hq)]
  rw [e1, e2]
  field_simp
  simp

/-- Second moment of the naive fluctuation estimator `E e^{-2σ} = [(1-p)e^{2a} + p e^{-2a}]^m`
(Eq. (iftsecond)). -/
theorem ift_second_moment (p : ℝ) (m : ℕ) :
    binExp p m (fun k => Real.exp (-2 * (affinity p * (2 * (k : ℝ) - m)))) =
      ((1 - p) * Real.exp (2 * affinity p) + p * Real.exp (-2 * affinity p)) ^ m := by
  rw [mgf_sigma]; congr 2

/-- For nonzero affinity the bracket in Eq. (iftsecond) exceeds one, so the second moment
grows exponentially in `m`. -/
theorem ift_second_bracket_gt_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hp : p ≠ 1 / 2) :
    1 < (1 - p) * Real.exp (2 * affinity p) + p * Real.exp (-2 * affinity p) := by
  have hq : 0 < 1 - p := by linarith
  have e1 : Real.exp (2 * affinity p) = (p / (1 - p)) ^ 2 := by
    rw [show 2 * affinity p = Real.log ((p / (1 - p)) ^ 2) by
      rw [Real.log_pow]; unfold affinity; push_cast; ring, Real.exp_log (by positivity)]
  have e2 : Real.exp (-2 * affinity p) = ((1 - p) / p) ^ 2 := by
    rw [show -2 * affinity p = Real.log (((1 - p) / p) ^ 2) by
      rw [Real.log_pow, show (1 - p) / p = (p / (1 - p))⁻¹ by rw [inv_div], Real.log_inv]
      unfold affinity; push_cast; ring, Real.exp_log (by positivity)]
  rw [e1, e2]
  have key : (1 - p) * (p / (1 - p)) ^ 2 + p * ((1 - p) / p) ^ 2 =
      (p ^ 3 + (1 - p) ^ 3) / (p * (1 - p)) := by field_simp
  rw [key, lt_div_iff₀ (by positivity)]
  have : (2 * p - 1) ^ 2 > 0 := by
    have : 2 * p - 1 ≠ 0 := fun h => hp (by linarith)
    positivity
  nlinarith

/-! ### Relative entropy and total variation of the direction laws -/

lemma dbin_flip (p : ℝ) : dbin p (1 - p) = drate p := by
  unfold dbin drate
  rw [sub_sub_cancel, show (1 - p) / p = (p / (1 - p))⁻¹ by rw [inv_div], Real.log_inv]
  ring

/-- `D(Ber(p)^{⊗m} ‖ Ber(1-p)^{⊗m}) = m d(p)`. -/
theorem KL_bernProd {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    KL (bernProd p m) (bernProd (1 - p) m) = m * drate p := by
  unfold bernProd
  rw [KL_iidLaw (bern_isProb h0.le h1.le) (bern_isProb (by linarith) (by linarith)), KL_bern,
    dbin_flip]
  intro b hb
  cases b <;> simp [bern] at hb ⊢ <;> linarith

/-- Optimal equal-prior orientation error `e_m(p) = P(K < m/2) + ½ P(K = m/2)`
(Eq. (bayes)). -/
noncomputable def bayesErrBin (m : ℕ) (p : ℝ) : ℝ :=
  binExp p m (fun k => if 2 * k < m then 1 else if 2 * k = m then 1 / 2 else 0)

/-- `e_m(p)` written with the binomial mass function, exactly as in Eq. (bayes). -/
theorem bayesErrBin_eq_sum (m : ℕ) (p : ℝ) :
    bayesErrBin m p = ∑ k ∈ range (m + 1),
      (if 2 * k < m then 1 else if 2 * k = m then 1 / 2 else 0) * binPmf m p k := by
  have hf : ∀ (f : ℕ → ℝ), binExp p m f =
      ∑ k ∈ range (m + 1), f k * binExp p m (fun j => if j = k then 1 else 0) := by
    intro f
    unfold binExp
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hx : ones x ∈ range (m + 1) := by
      have := ones_jumpRev x; rw [mem_range]; omega
    rw [sum_eq_single (ones x)]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hx h
  unfold bayesErrBin
  rw [hf]
  simp_rw [binExp_indicator]

/-- Sign structure of the likelihood ratio: for `p ≥ 1/2` the forward weight dominates
exactly when `2K > m`. -/
lemma bern_sign {p : ℝ} (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) {m k : ℕ} (hk : k ≤ m) :
    (m < 2 * k → (1 - p) ^ k * p ^ (m - k) ≤ p ^ k * (1 - p) ^ (m - k)) ∧
    (2 * k < m → p ^ k * (1 - p) ^ (m - k) ≤ (1 - p) ^ k * p ^ (m - k)) ∧
    (2 * k = m → p ^ k * (1 - p) ^ (m - k) = (1 - p) ^ k * p ^ (m - k)) := by
  have hq : 1 - p ≤ p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r, k = (m - k) + r := ⟨k - (m - k), by omega⟩
    set j := m - k
    rw [hr, pow_add, pow_add]
    have := pow_le_pow_left₀ hq0 hq r
    have h2 : 0 ≤ (1 - p) ^ (m - k) * p ^ (m - k) := by positivity
    nlinarith
  · obtain ⟨r, hr⟩ : ∃ r, m - k = k + r := ⟨m - k - k, by omega⟩
    set j := m - k
    rw [hr, pow_add, pow_add]
    have := pow_le_pow_left₀ hq0 hq r
    have h2 : 0 ≤ p ^ k * (1 - p) ^ k := by positivity
    nlinarith
  · rw [show m - k = k by omega]; ring

/-- **Eqs. (ringtv), (bayes)**: `TV(Ber(p)^{⊗m}, Ber(1-p)^{⊗m}) = 1 - 2 e_m(p)` for `p ≥ 1/2`. -/
theorem TV_bernProd {p : ℝ} (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    TV (bernProd p m) (bernProd (1 - p) m) = 1 - 2 * bayesErrBin m p := by
  set sg : ℕ → ℝ := fun k => if m < 2 * k then 1 else if 2 * k < m then -1 else 0
  have habs : ∀ x : Fin m → Bool, |bernProd p m x - bernProd (1 - p) m x| =
      (bernProd p m x - bernProd (1 - p) m x) * sg (ones x) := by
    intro x
    have hle : ones x ≤ m := by have := ones_jumpRev x; omega
    obtain ⟨s1, s2, s3⟩ := bern_sign hp h1 hle
    rw [bernProd_eq, bernProd_eq, sub_sub_cancel]
    simp only [sg]
    split_ifs with ha hb
    · rw [abs_of_nonneg (by linarith [s1 ha]), mul_one]
    · rw [abs_of_nonpos (by linarith [s2 hb]), mul_neg_one, neg_sub]
    · rw [s3 (by omega), sub_self, abs_zero, zero_mul]
  have hsg : ∀ x : Fin m → Bool, sg (ones (jumpRev x)) = - sg (ones x) := by
    intro x
    have := ones_jumpRev x
    simp only [sg]
    split_ifs <;> first | (exfalso; omega) | rfl | norm_num
  have hrev : ∑ x, bernProd (1 - p) m x * sg (ones x) = -∑ x, bernProd p m x * sg (ones x) := by
    calc ∑ x, bernProd (1 - p) m x * sg (ones x)
        = ∑ x, bernProd p m (jumpRev x) * sg (ones x) := by simp_rw [bernProd_jumpRev]
      _ = ∑ y, bernProd p m y * sg (ones (jumpRev y)) :=
          Fintype.sum_equiv (Function.Involutive.toPerm _ (jumpRev_involutive m)) _ _
            (fun x => by simp [jumpRev_involutive m x])
      _ = -∑ x, bernProd p m x * sg (ones x) := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun x _ => ?_; rw [hsg]; ring
  have hTV : TV (bernProd p m) (bernProd (1 - p) m) = binExp p m sg := by
    unfold TV binExp
    simp_rw [habs, sub_mul, sum_sub_distrib, hrev]
    ring
  rw [hTV]
  have e : sg = fun k => 1 + (-2) * (if 2 * k < m then 1 else if 2 * k = m then 1 / 2 else 0) := by
    funext k
    simp only [sg]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [e, binExp_add, binExp_one, binExp_const_mul]
  unfold bayesErrBin
  ring

/-! ### Concentration: Chernoff, Hoeffding and Chebyshev bounds -/

/-- Probability that the count is at most `m/2`. -/
noncomputable def lowerTail (m : ℕ) (p : ℝ) : ℝ :=
  binExp p m (fun k => if 2 * k ≤ m then 1 else 0)

lemma bayesErrBin_le_lowerTail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    bayesErrBin m p ≤ lowerTail m p := by
  refine binExp_mono h0 h1 m fun k => ?_
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma bayesErrBin_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) : 0 ≤ bayesErrBin m p := by
  unfold bayesErrBin binExp
  exact sum_nonneg fun x _ => mul_nonneg ((bernProd_isProb h0 h1 m).nonneg x)
    (by dsimp only; split_ifs <;> norm_num)

/-- **Chernoff bound** (Eqs. (chernoffraw), (chernoffsharp)):
`P(K ≤ m/2) ≤ [2√(p(1-p))]^m` for `1/2 ≤ p < 1`. -/
theorem lowerTail_le_chernoff {p : ℝ} (hp : 1 / 2 ≤ p) (h1 : p < 1) (m : ℕ) :
    lowerTail m p ≤ (2 * Real.sqrt (p * (1 - p))) ^ m := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  set v := Real.sqrt (1 - p)
  set w := Real.sqrt p
  have hv : 0 < v := Real.sqrt_pos.mpr hq0
  have hw : 0 < w := Real.sqrt_pos.mpr hp0
  have hv2 : v ^ 2 = 1 - p := Real.sq_sqrt hq0.le
  have hw2 : w ^ 2 = p := Real.sq_sqrt hp0.le
  set u := v / w
  have hu : 0 < u := div_pos hv hw
  have hu1 : u ≤ 1 := by
    rw [div_le_one hw]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu2 : u ^ 2 = (1 - p) / p := by rw [div_pow, hv2, hw2]
  have hpt : ∀ k : ℕ, (if 2 * k ≤ m then (1 : ℝ) else 0) ≤ (1 / u ^ m) * (u ^ 2) ^ k := by
    intro k
    split_ifs with hk
    · rw [← pow_mul, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one hu.le hu1 hk
    · positivity
  calc lowerTail m p ≤ binExp p m (fun k => (1 / u ^ m) * (u ^ 2) ^ k) :=
        binExp_mono hp0.le h1.le m hpt
    _ = (1 / u ^ m) * (1 - p + p * u ^ 2) ^ m := by rw [binExp_const_mul, binExp_pow]
    _ = (2 * (w * v)) ^ m := by
        rw [hu2, show 1 - p + p * ((1 - p) / p) = 2 * (1 - p) by field_simp; ring,
          ← hv2, show u = v / w from rfl, div_pow, one_div_div, ← div_pow, ← mul_pow]
        congr 1
        field_simp
    _ = (2 * Real.sqrt (p * (1 - p))) ^ m := by
        rw [Real.sqrt_mul hp0.le]

lemma two_sqrt_le_exp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    2 * Real.sqrt (p * (1 - p)) ≤ Real.exp (-2 * (p - 1 / 2) ^ 2) := by
  have hA : 0 ≤ 2 * Real.sqrt (p * (1 - p)) := by positivity
  have hB : 0 ≤ Real.exp (-2 * (p - 1 / 2) ^ 2) := (Real.exp_pos _).le
  refine (pow_le_pow_iff_left₀ hA hB (two_ne_zero)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by nlinarith), ← Real.exp_nat_mul]
  have := Real.add_one_le_exp (-4 * (p - 1 / 2) ^ 2)
  push_cast
  rw [show (2 : ℝ) * (-2 * (p - 1 / 2) ^ 2) = -4 * (p - 1 / 2) ^ 2 by ring]
  nlinarith

/-- **Eq. (hoeffding)**: `e_m(p) ≤ e^{-2m(p-1/2)²}` for `1/2 ≤ p < 1`. -/
theorem bayesErrBin_le_hoeffding {p : ℝ} (hp : 1 / 2 ≤ p) (h1 : p < 1) (m : ℕ) :
    bayesErrBin m p ≤ Real.exp (-2 * m * (p - 1 / 2) ^ 2) := by
  calc bayesErrBin m p ≤ lowerTail m p := bayesErrBin_le_lowerTail (by linarith) h1.le m
    _ ≤ (2 * Real.sqrt (p * (1 - p))) ^ m := lowerTail_le_chernoff hp h1 m
    _ ≤ Real.exp (-2 * (p - 1 / 2) ^ 2) ^ m :=
        pow_le_pow_left₀ (by positivity) (two_sqrt_le_exp (by linarith) h1.le) m
    _ = Real.exp (-2 * m * (p - 1 / 2) ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The sharp Chernoff exponent `I(p) = -½ log(4p(1-p))` (Eq. (chernoffsharp)). -/
noncomputable def chernoffExp (p : ℝ) : ℝ := -(1 / 2) * Real.log (4 * p * (1 - p))

/-- `[2√(p(1-p))]^m = e^{-m I(p)}` (Eq. (chernoffsharp)). -/
theorem chernoff_eq_exp {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    (2 * Real.sqrt (p * (1 - p))) ^ m = Real.exp (-(m * chernoffExp p)) := by
  have hq : 0 < 1 - p := by linarith
  have : 2 * Real.sqrt (p * (1 - p)) = Real.exp (-chernoffExp p) := by
    unfold chernoffExp
    have hpos : 0 < 4 * p * (1 - p) := by positivity
    have h4 : Real.sqrt (4 * p * (1 - p)) = Real.exp (Real.log (4 * p * (1 - p)) * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    have h2 : 2 * Real.sqrt (p * (1 - p)) = Real.sqrt (4 * p * (1 - p)) := by
      rw [show 4 * p * (1 - p) = 2 ^ 2 * (p * (1 - p)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (p * (1 - p)),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2, h4]; ring_nf
  rw [this, ← Real.exp_nat_mul]; ring_nf

/-- The sharp exponent dominates the Hoeffding exponent: `I(p) ≥ 2(p-1/2)²`, positive for
`p ≠ 1/2` (Eq. (chernoffsharp)). -/
theorem chernoffExp_ge {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    2 * (p - 1 / 2) ^ 2 ≤ chernoffExp p := by
  unfold chernoffExp
  have hq : 0 < 1 - p := by linarith
  have hpos : 0 < 4 * p * (1 - p) := by positivity
  have := Real.log_le_sub_one_of_pos hpos
  nlinarith

/-- **Chebyshev bound** for the lower tail of the count: for `t > 0`,
`P(K ≤ m(p - t)) ≤ p(1-p)/(m t²)`. -/
theorem lowerTail_chebyshev {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : 0 < t) :
    binExp p m (fun k => if (k : ℝ) ≤ m * (p - t) then 1 else 0) ≤ p * (1 - p) / (m * t ^ 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ k : ℕ, (if (k : ℝ) ≤ m * (p - t) then (1 : ℝ) else 0) ≤
      (1 / (m * t) ^ 2) * ((k : ℝ) ^ 2 + ((-(2 * m * p)) * (k : ℝ) + (m * p) ^ 2 * 1)) := by
    intro k
    have hsq : (k : ℝ) ^ 2 + ((-(2 * m * p)) * (k : ℝ) + (m * p) ^ 2 * 1) = ((k : ℝ) - m * p) ^ 2 :=
      by ring
    rw [hsq]
    split_ifs with hk
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      have : m * t ≤ m * p - k := by nlinarith
      have h2 : 0 ≤ m * t := by positivity
      nlinarith
    · positivity
  calc _ ≤ binExp p m (fun k => (1 / (m * t) ^ 2) *
        ((k : ℝ) ^ 2 + ((-(2 * m * p)) * (k : ℝ) + (m * p) ^ 2 * 1))) := binExp_mono h0 h1 m hpt
    _ = (1 / (m * t) ^ 2) * (m * p * (1 - p)) := by
        rw [binExp_const_mul, binExp_add, binExp_add, binExp_const_mul, binExp_const_mul,
          binExp_sq, binExp_id, binExp_one]
        ring
    _ = p * (1 - p) / (m * t ^ 2) := by field_simp

end Arrow

end BernoulliPart


/-! ════════════════════════════════════════════════════════════════════
    Part: Ring
    ════════════════════════════════════════════════════════════════════ -/

section RingPart

/-!
# Section 5: a bounded-rate thermodynamic core (the driven three-state ring)

**Physical input (treated as established physics, not re-derived).** The stationary
continuous-time Markov jump process on `ℤ₃` with clockwise/counter-clockwise rates
`k₊ = κ e^{a/2}`, `k₋ = κ e^{-a/2}` has the path density (Eq. (ringdensity))
`P(ω) = ⅓ e^{-λT} k₊^K k₋^{N-K}` with respect to ordered jump times; conditionally on `N(T) = m`
the jump directions are i.i.d. `Ber(p)` with `p = k₊/(k₊+k₋)`, independent of the initial site
and of the jump times, whose conditional laws are the same under the two hypotheses; the jump
count is Poisson. Thermodynamic consistency identifies the log path-probability ratio with the
entropy production (Eq. (thermoid)). We take these as the modelling assumptions and formalise
everything that follows from them.

Formalised here:
* rates, uniform stationarity, local detailed balance and cycle affinity;
* the entropy production `σ = a(2K - N)` from the path densities (Eq. (ringsigma));
* `p = e^a/(1+e^a)` and `d(p) = (2p-1)log(p/(1-p)) = a tanh(a/2) > 0` (Eqs. (bernoulli), (drate));
* sufficiency of the direction string (no KL loss when discarding a variable with a common
  conditional law);
* **Theorem `thm:ring`** (Eqs. (ringkl)–(ringcomp)) in finite and asymptotic form;
* encoded likelihoods and fluctuation relations (Eqs. (encodedprob)–(encodeddft));
* the absolute current has the same law under both hypotheses;
* the fixed-count acceptance probability `e^{-m} m^m/m! ∼ 1/√(2πm)` (Eq. (acceptance)).
-/


open Finset Real Filter Asymptotics

namespace Arrow

/-! ### Rates, stationarity and local detailed balance -/

/-- Clockwise rate `k₊ = κ e^{a/2}`. -/
noncomputable def kPlus (κ a : ℝ) : ℝ := κ * Real.exp (a / 2)

/-- Counter-clockwise rate `k₋ = κ e^{-a/2}`. -/
noncomputable def kMinus (κ a : ℝ) : ℝ := κ * Real.exp (-(a / 2))

/-- Escape rate `λ = k₊ + k₋`. -/
noncomputable def escapeRate (κ a : ℝ) : ℝ := kPlus κ a + kMinus κ a

/-- Transition rates of the ring on `ℤ₃` (`Fin 3`). -/
noncomputable def ringRate (κ a : ℝ) (r s : Fin 3) : ℝ :=
  if s = r + 1 then kPlus κ a else if s = r - 1 then kMinus κ a else 0

/-- The uniform distribution is stationary: the probability flux into every site equals the
flux out of it. -/
theorem ring_uniform_stationary (κ a : ℝ) (s : Fin 3) :
    ∑ r, (1 / 3 : ℝ) * ringRate κ a r s = (1 / 3) * escapeRate κ a := by
  fin_cases s <;> simp (config := { decide := true }) [ringRate, Fin.sum_univ_three, escapeRate] <;>
    ring

/-- Local detailed balance: a clockwise jump carries the dimensionless entropy flow `a`. -/
theorem ring_ldb (κ a : ℝ) (hκ : 0 < κ) : Real.log (kPlus κ a / kMinus κ a) = a := by
  unfold kPlus kMinus
  rw [mul_div_mul_left _ _ hκ.ne', ← Real.exp_sub, Real.log_exp]; ring

/-- The cycle affinity of the driven ring is `3a`. -/
theorem ring_cycle_affinity (κ a : ℝ) (hκ : 0 < κ) :
    Real.log ((kPlus κ a / kMinus κ a) ^ 3) = 3 * a := by
  rw [Real.log_pow, ring_ldb κ a hκ]; norm_num

/-- The jump bias `p = k₊/(k₊+k₋) = e^a/(1+e^a)` (Eq. (bernoulli)). -/
theorem jump_bias (κ a : ℝ) (hκ : 0 < κ) :
    kPlus κ a / (kPlus κ a + kMinus κ a) = Real.exp a / (1 + Real.exp a) := by
  unfold kPlus kMinus
  have h1 : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(a / 2)) * Real.exp (a / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have := Real.exp_pos (a / 2)
  have := Real.exp_pos (-(a / 2))
  field_simp
  nlinarith [h1, h2]

/-- The bias exceeds `1/2` iff the affinity is positive. -/
theorem bias_gt_half {a : ℝ} (ha : 0 < a) : 1 / 2 < Real.exp a / (1 + Real.exp a) := by
  have := Real.one_lt_exp_iff.mpr ha
  rw [lt_div_iff₀ (by positivity)]; linarith

/-- The affinity per jump recovered from the bias is `a`. -/
theorem affinity_of_bias (a : ℝ) : affinity (Real.exp a / (1 + Real.exp a)) = a := by
  unfold affinity
  have h := Real.exp_pos a
  rw [show Real.exp a / (1 + Real.exp a) / (1 - Real.exp a / (1 + Real.exp a)) = Real.exp a by
    field_simp; ring, Real.log_exp]

/-- **Eq. (drate)**: `d(p) = (2p-1) log(p/(1-p)) = a tanh(a/2)` for `p = e^a/(1+e^a)`. -/
theorem drate_eq_tanh (a : ℝ) : drate (Real.exp a / (1 + Real.exp a)) = a * Real.tanh (a / 2) := by
  unfold drate
  have h := affinity_of_bias a
  unfold affinity at h
  rw [h, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have e1 : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, Real.exp_neg]
  have := Real.exp_pos (a / 2)
  field_simp
  ring

/-- `d(p) > 0` for `p ≠ 1/2` in `(0,1)`. -/
theorem drate_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hp : p ≠ 1 / 2) : 0 < drate p := by
  unfold drate
  have hq : 0 < 1 - p := by linarith
  rcases lt_or_gt_of_ne hp with h | h
  · have : Real.log (p / (1 - p)) < 0 :=
      Real.log_neg (div_pos h0 hq) (by rw [div_lt_one hq]; linarith)
    nlinarith
  · have : 0 < Real.log (p / (1 - p)) :=
      Real.log_pos (by rw [one_lt_div hq]; linarith)
    nlinarith

/-! ### Path densities and the entropy production -/

/-- Forward path density of a path with `N` jumps, `K` of them clockwise (Eq. (ringdensity)).
This formula is the physical input. -/
noncomputable def ringDensity (κ a T : ℝ) (N K : ℕ) : ℝ :=
  (1 / 3) * Real.exp (-(escapeRate κ a * T)) * kPlus κ a ^ K * kMinus κ a ^ (N - K)

/-- **Eq. (ringsigma)**: the reversed path exchanges `K` and `N - K`, the stationary boundary
terms cancel, and the entropy production is `σ = a(2K - N)`. -/
theorem ring_sigma (κ a T : ℝ) (hκ : 0 < κ) {N K : ℕ} (hK : K ≤ N) :
    Real.log (ringDensity κ a T N K / ringDensity κ a T N (N - K)) = a * (2 * K - N) := by
  unfold ringDensity
  rw [Nat.sub_sub_self hK]
  have hp : 0 < kPlus κ a := by unfold kPlus; positivity
  have hm : 0 < kMinus κ a := by unfold kMinus; positivity
  rw [show 1 / 3 * Real.exp (-(escapeRate κ a * T)) * kPlus κ a ^ K * kMinus κ a ^ (N - K) /
      (1 / 3 * Real.exp (-(escapeRate κ a * T)) * kPlus κ a ^ (N - K) * kMinus κ a ^ K) =
      (kPlus κ a / kMinus κ a) ^ K / (kPlus κ a / kMinus κ a) ^ (N - K) by
    rw [div_pow, div_pow]; field_simp]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, ring_ldb κ a hκ,
    Nat.cast_sub hK]
  ring

/-- The representative computational choice `p = 3/4` corresponds to `a = log 3`. -/
theorem bias_log_three : Real.exp (Real.log 3) / (1 + Real.exp (Real.log 3)) = 3 / 4 := by
  rw [Real.exp_log (by norm_num)]; norm_num

/-! ### Sufficiency of the direction string -/

/-- **Sufficiency**: if the remaining path variables (initial site, jump times; here any
finite variable `W`) are produced from the direction string by a channel `C` that is common to
both hypotheses, discarding them loses no relative entropy. -/
theorem sufficient_statistic_no_loss {X W : Type*} [Fintype X] [Fintype W] {C : X → W → ℝ}
    (hC : IsChannel C) (P Q : X → ℝ) : KL (joint C P) (joint C Q) = KL P Q :=
  KL_joint hC

/-! ### Theorem `thm:ring` -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Encoded forward fixed-count ring law `P_m`. -/
noncomputable def ringP (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) : D × (Fin m → Bool) → ℝ :=
  encLaw F h jumpRev (bernProd p m)

/-- Encoded reversed-path ring law `Q_m`. -/
noncomputable def ringQ (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) : D × (Fin m → Bool) → ℝ :=
  encLaw F h jumpRev (bernProd (1 - p) m)

lemma ringQ_eq (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) :
    ringQ F h p m = encLaw F h jumpRev (fun x => bernProd p m (jumpRev x)) := by
  unfold ringQ; congr 1; funext x; rw [bernProd_jumpRev]

/-- **Theorem `thm:ring` (statistical part)**, Eqs. (ringkl)–(hoeffding): for `1/2 < p < 1`,
* `D(P_m‖Q_m) = m d(p)` and `d(p) > 0`,
* `TV(P_m,Q_m) = 1 - 2 e_m(p)`,
* `e_m(p) ≤ e^{-2m(p-1/2)²}`,
* the mean raw entropy production under the forward law is `m d(p)` (Eq. (ringkl), first
  equality, with the physical identification Eq. (thermoid)). -/
theorem ring_statistics [Nonempty D] (F : D ≃ D) (h : D → Bool) {p : ℝ} (hp : 1 / 2 < p)
    (hp1 : p < 1) (m : ℕ) :
    KL (ringP F h p m) (ringQ F h p m) = m * drate p ∧ 0 < drate p ∧
    TV (ringP F h p m) (ringQ F h p m) = 1 - 2 * bayesErrBin m p ∧
    bayesErrBin m p ≤ Real.exp (-2 * m * (p - 1 / 2) ^ 2) ∧
    expect (bernProd p m) (llr (bernProd p m) (bernProd (1 - p) m)) = m * drate p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hKL, hTV, -⟩ := universal_concealment F h (jumpRev_involutive m)
    (bernProd_isProb hp0.le hp1.le m)
  have e : (fun x => bernProd p m (jumpRev x)) = bernProd (1 - p) m := by
    funext x; rw [bernProd_jumpRev]
  rw [e] at hKL hTV
  refine ⟨?_, drate_pos hp0 hp1 (by linarith), ?_, bayesErrBin_le_hoeffding hp.le hp1 m, ?_⟩
  · unfold ringP ringQ; rw [hKL, KL_bernProd hp0 hp1]
  · unfold ringP ringQ; rw [hTV, TV_bernProd hp.le hp1.le]
  · rw [← mean_sigma]
    unfold expect binExp
    exact sum_congr rfl fun x _ => by rw [llr_bernProd hp0 hp1]

/-- **Theorem `thm:ring` (computational part, finite form)**, Eq. (ringcomp): if the hard-core
experiment resists the class `TH` up to advantage `e`, and the reductions (sampling
`Ber(p)^{⊗m}` or `Ber(1-p)^{⊗m}`, reversal, composition) of the record tests lie in `TH`,
then every record test has advantage at most `2e`. -/
theorem ring_concealment [Nonempty D] (F : D ≃ D) (h : D → Bool) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (m : ℕ) (TR : Set (D × (Fin m → Bool) → ℝ)) (TH : Set (D × Bool → ℝ))
    (e : ℝ) (hhc : AdvLE TH (hcReal F h) (hcIdeal F) e)
    (hred : ∀ A ∈ TR, redTest jumpRev (bernProd p m) A ∈ TH ∧
      redTest jumpRev (bernProd (1 - p) m) A ∈ TH) :
    AdvLE TR (ringP F h p m) (ringQ F h p m) (2 * e) := by
  have := (universal_concealment F h (jumpRev_involutive m) (bernProd_isProb hp0 hp1 m)).2.2
    TR TH e hhc
  have e' : (fun x => bernProd p m (jumpRev x)) = bernProd (1 - p) m := by
    funext x; rw [bernProd_jumpRev]
  rw [e'] at this
  exact this hred

/-- **Theorem `thm:ring`, asymptotic form** (`m = 2n`): relative entropy `2n d(p) = Θ(n)`,
unrestricted advantage `TV ≥ 1 - 2 e^{-4n(p-1/2)²} = 1 - e^{-Ω(n)}`, and — under the hard-core
assumption and the polynomial-overhead closure of the reduction — negligible advantage for every
polynomial-size observer. -/
theorem ring_separation (Dn : ℕ → Type*) [∀ n, Fintype (Dn n)] [∀ n, DecidableEq (Dn n)]
    [∀ n, Nonempty (Dn n)] (F : ∀ n, Dn n ≃ Dn n) (h : ∀ n, Dn n → Bool)
    (TH : ∀ n, ℕ → Set (Dn n × Bool → ℝ)) (hhc : HardCoreAssumption Dn F h TH)
    {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (TR : ∀ n, ℕ → Set (Dn n × (Fin (2 * n) → Bool) → ℝ)) (c : ℕ → ℕ) (hc : PolySize c)
    (hred : ∀ n s, ∀ A ∈ TR n s, redTest jumpRev (bernProd p (2 * n)) A ∈ TH n (s + c n) ∧
      redTest jumpRev (bernProd (1 - p) (2 * n)) A ∈ TH n (s + c n)) :
    (∀ n : ℕ, KL (ringP (F n) (h n) p (2 * n)) (ringQ (F n) (h n) p (2 * n)) =
      2 * n * drate p) ∧ 0 < drate p ∧
    (∀ n : ℕ, 1 - 2 * Real.exp (-4 * n * (p - 1 / 2) ^ 2) ≤
      TV (ringP (F n) (h n) p (2 * n)) (ringQ (F n) (h n) p (2 * n))) ∧
    (∀ s : ℕ → ℕ, PolySize s → ∃ ε : ℕ → ℝ, Negligible ε ∧
      ∀ n, AdvLE (TR n (s n)) (ringP (F n) (h n) p (2 * n)) (ringQ (F n) (h n) p (2 * n))
        (ε n)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun n => ?_, drate_pos hp0 hp1 (by linarith), fun n => ?_, fun s hs => ?_⟩
  · rw [(ring_statistics (F n) (h n) hp hp1 (2 * n)).1]; push_cast; ring
  · obtain ⟨-, -, hTV, hH, -⟩ := ring_statistics (F n) (h n) hp hp1 (2 * n)
    rw [hTV]
    have : Real.exp (-2 * ((2 * n : ℕ) : ℝ) * (p - 1 / 2) ^ 2) =
        Real.exp (-4 * n * (p - 1 / 2) ^ 2) := by push_cast; ring_nf
    linarith
  · obtain ⟨ε, hε, hb⟩ := hhc (fun n => s n + c n) (hs.add hc)
    exact ⟨fun n => 2 * ε n, hε.const_mul 2, fun n =>
      ring_concealment (F n) (h n) hp0.le hp1.le (2 * n) _ _ (ε n) (hb n) (hred n (s n))⟩

/-! ### Likelihoods and fluctuation relations in encoded coordinates -/

lemma ringQ_eq_comp (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) :
    ringQ F h p m = fun r => ringP F h p m (recRev jumpRev r) := by
  rw [ringQ_eq]; exact encLaw_reverse F h (jumpRev_involutive m) _

/-- **Eq. (encodedprob)**: `P_m(y,z) = 2^{-d} p^{|j|}(1-p)^{m-|j|}` with
`j = θ_m^{h(F⁻¹ y)} z` (here `2^{-d} = 1/|D|`). -/
theorem ringP_apply (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) (y : D) (z : Fin m → Bool) :
    ringP F h p m (y, z) = (1 / Fintype.card D) *
      (p ^ ones (thetaPow jumpRev (h (F.symm y)) z) *
        (1 - p) ^ (m - ones (thetaPow jumpRev (h (F.symm y)) z))) := by
  unfold ringP encLaw
  rw [show encoder F h jumpRev = encoderEquiv F h jumpRev (jumpRev_involutive m) from rfl,
    push_equiv]
  simp [encoderEquiv, prodLaw, unif, bernProd_eq]

/-- **Eq. (encodedprob)** for the reversed law. -/
theorem ringQ_apply (F : D ≃ D) (h : D → Bool) (p : ℝ) (m : ℕ) (y : D) (z : Fin m → Bool) :
    ringQ F h p m (y, z) = (1 / Fintype.card D) *
      ((1 - p) ^ ones (thetaPow jumpRev (h (F.symm y)) z) *
        p ^ (m - ones (thetaPow jumpRev (h (F.symm y)) z))) := by
  unfold ringQ
  have := ringP_apply F h (1 - p) m y z
  unfold ringP at this
  rw [this, sub_sub_cancel]

lemma ringP_pos [Nonempty D] (F : D ≃ D) (h : D → Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (r : D × (Fin m → Bool)) : 0 < ringP F h p m r := by
  obtain ⟨y, z⟩ := r
  rw [ringP_apply]
  have : 0 < 1 - p := by linarith
  have : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  positivity

/-- **Eq. (encodedllr)**: the accessible record determines a unique entropy-production value
`ℓ_m(y,z) = a(2|j| - m)`. -/
theorem ring_encoded_llr [Nonempty D] (F : D ≃ D) (h : D → Bool) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (m : ℕ) (y : D) (z : Fin m → Bool) :
    llr (ringP F h p m) (ringQ F h p m) (y, z) =
      affinity p * (2 * (ones (thetaPow jumpRev (h (F.symm y)) z) : ℝ) - m) := by
  rw [← llr_bernProd hp0 hp1]
  unfold llr
  rw [ringP_apply, ringQ_apply, bernProd_eq, bernProd_eq, sub_sub_cancel]
  have : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [mul_div_mul_left _ _ (by positivity)]

/-- **Eqs. (encodedift), (encodeddft)**: in encoded coordinates the likelihood is odd under the
public reversal, `E_{P_m} e^{-ℓ_m} = 1`, and `P_m(ℓ_m = u) = e^u P_m(ℓ_m = -u)`. -/
theorem ring_encoded_fluctuations [Nonempty D] (F : D ≃ D) (h : D → Bool) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (m : ℕ) :
    (∀ r, llr (ringP F h p m) (ringQ F h p m) (recRev jumpRev r) =
      - llr (ringP F h p m) (ringQ F h p m) r) ∧
    expect (ringP F h p m) (fun r => Real.exp (- llr (ringP F h p m) (ringQ F h p m) r)) = 1 ∧
    ∀ u : ℝ, ∑ r ∈ univ.filter (fun r => llr (ringP F h p m) (ringQ F h p m) r = u),
        ringP F h p m r =
      Real.exp u * ∑ r ∈ univ.filter (fun r => llr (ringP F h p m) (ringQ F h p m) r = -u),
        ringP F h p m r := by
  have hτ : Function.Involutive (recRev (D := D) (jumpRev (m := m))) := by
    intro r; simp [recRev, jumpRev_involutive m r.2]
  rw [ringQ_eq_comp]
  exact ⟨llr_reversal _ _ hτ, integral_fluctuation (encLaw_isProb F h _
    (bernProd_isProb hp0.le hp1.le m)) (ringP_pos F h hp0 hp1 m) _ hτ,
    detailed_fluctuation (ringP_pos F h hp0 hp1 m) _ hτ⟩


end Arrow
end RingPart
