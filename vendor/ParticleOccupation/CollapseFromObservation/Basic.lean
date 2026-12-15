import Mathlib

set_option linter.style.header false

/-!
# Collapse from observation: shared definitions

COLLAPSE-1, 29 November 2026. The author's hypothesis (msg_841, restated and confirmed msg_846):
an observation is a photon whose wave overlaps the observed wave in the internal dimensions, whose
own outcome differs according to which part of the observed wave it met; that overlap makes each
part a separate, complete wave; the Granularity lets a complete wave carry only whole units, and
conservation fixes the total; so only a few outcomes are possible.

This module holds the definitions every part uses. It states no physics premise.

* `pair x y = ∑ conj (x i) * y i`: the pairing of two waves on one fibre in a registered
  orthonormal comparison basis (II-geometry, "Which comparisons have a value?", `a† G b` with
  `G = 1`).
* `action x = ∑ |x i|²`: the action of a wave in canonical coefficients (GT eq. (1),
  `Q = ∑ |b_j|²`). The square here is the canonical normalization of the action, not a
  probability postulate.
* `ShareSet k Q`: the ways to split a positive whole `Q` among `k` parts with nonnegative shares.
* `OnePart p`: one part carries the whole; `Spread p`: at least two parts carry a share.
-/

open Finset

namespace CollapseFromObservation

/-- The pairing of two waves on one fibre in a registered orthonormal comparison basis,
`⟨x, y⟩ = ∑ conj (x i) * y i` (II-geometry, "Which comparisons have a value?", the coefficient
form `a† G b` with `G = 1`). Mathematics. -/
def pair {n : ℕ} (x y : Fin n → ℂ) : ℂ := ∑ i, star (x i) * y i

/-- The action of a wave in canonical coefficients, `Q = ∑ |b_j|²` (GT eq. (1)). -/
def action {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

/-- The ways to split a whole `Q` among `k` parts: nonnegative shares whose sum is `Q`.
Conservation of the whole is the sum condition. Mathematics. -/
def ShareSet (k : ℕ) (Q : ℝ) : Set (Fin k → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = Q}

/-- One part carries the whole: every other part has share zero. -/
def OnePart {k : ℕ} (p : Fin k → ℝ) : Prop :=
  ∃ j, ∀ i, i ≠ j → p i = 0

/-- At least two different parts carry a positive share. -/
def Spread {k : ℕ} (p : Fin k → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j

theorem action_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ action x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

theorem pair_self {n : ℕ} (x : Fin n → ℂ) : pair x x = (action x : ℂ) := by
  unfold pair action
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem normSq_exp_real_mul_I (x : ℝ) :
    Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem exp_real_mul_I_mul_star (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * star (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, normSq_exp_real_mul_I]
  simp

/-- Reordering four finite sums. Mathematics. -/
theorem sum_swap4 {α β γ δ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (f : α → β → γ → δ → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Reordering three finite sums. Mathematics. -/
theorem sum_swap3 {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (f : α → β → γ → R) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem action_eq_zero_iff {n : ℕ} (x : Fin n → ℂ) : action x = 0 ↔ x = 0 := by
  unfold action
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))]
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

theorem action_pos_iff {n : ℕ} (x : Fin n → ℂ) : 0 < action x ↔ x ≠ 0 := by
  have h := action_eq_zero_iff x
  constructor
  · intro hp hx
    rw [← h] at hx
    linarith
  · intro hx
    rcases (action_nonneg x).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (h.mp h1.symm) hx

theorem pair_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    pair (c • x) y = star c * pair x y := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

theorem pair_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    pair x (c • y) = c * pair x y := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem star_pair {n : ℕ} (x y : Fin n → ℂ) : star (pair x y) = pair y x := by
  unfold pair
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_star]
  ring

/-- Separation, II-geometry (MS A4 and A7 as stated there): literally disjoint support gives
zero pairing in the same pairing. Mathematics. -/
theorem pair_eq_zero_of_disjoint_support {n : ℕ} (x y : Fin n → ℂ)
    (h : ∀ i, x i = 0 ∨ y i = 0) : pair x y = 0 := by
  unfold pair
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with h | h <;> simp [h]

/-- With nonnegative shares of a positive whole, "not one part" is "at least two parts carry a
positive share". Mathematics. -/
theorem not_onePart_iff_spread {k : ℕ} {Q : ℝ} (hQ : 0 < Q) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k Q) : ¬ OnePart p ↔ Spread p := by
  obtain ⟨hnn, hsum⟩ := hp
  constructor
  · intro hnot
    -- some part carries a positive share, since the total is positive
    have hex : ∃ j, 0 < p j := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
      linarith
    obtain ⟨j, hj⟩ := hex
    unfold OnePart at hnot
    push Not at hnot
    obtain ⟨i, hij, hi⟩ := hnot j
    exact ⟨i, j, hij, lt_of_le_of_ne (hnn i) (Ne.symm hi), hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩ ⟨l, hl⟩
    by_cases hil : i = l
    · subst hil
      exact (ne_of_gt hj) (hl j (Ne.symm hij))
    · exact (ne_of_gt hi) (hl i hil)

end CollapseFromObservation
