import Coelestis.SoftMatter.SquareSAWRefinement
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# A strict square-lattice connective-constant bound (PS-04)

For nearest-neighbour self-avoiding walks on the integer square lattice, encode the
first step and subsequent relative turns. Three consecutive quarter turns in the
same direction close a unit square. Erasing the two forbidden triples gives
`sawCount (3 * k + 1) ≤ 4 * 25 ^ k`. If the connective constant cubed exceeded 25,
its powers would eventually violate this bound. The exponent and amplitude in
the scaling conjecture remain open.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

def turnLeft : Fin 4 → Fin 4
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0

/-- Turn codes 0, 1, 2 stand for straight, left, and right. -/
def turnStep (d : Fin 4) (t : Fin 3) : Fin 4 :=
  if t = 0 then d else if t = 1 then turnLeft d else flipStep (turnLeft d)

def turnCode (d e : Fin 4) : Fin 3 :=
  if e = d then 0 else if e = turnLeft d then 1 else 2

private theorem turnStep_turnCode (d e : Fin 4) (hne : e ≠ flipStep d) :
    turnStep d (turnCode d e) = e := by
  fin_cases d <;> fin_cases e <;> first | decide | exact (hne rfl).elim

private theorem square_turn_sum (d : Fin 4) (t : Fin 3) (ht : t = 1 ∨ t = 2) :
    sqStep d + sqStep (turnStep d t) + sqStep (turnStep (turnStep d t) t) +
      sqStep (turnStep (turnStep (turnStep d t) t) t) = 0 := by
  rcases ht with rfl | rfl <;> fin_cases d <;> decide

private theorem four_step_sum_ne_zero {n : ℕ} {walk : Fin n → Fin 4}
    (hwalk : IsSAW walk) (j : ℕ) (hj : j + 3 < n) :
    sqStep (walk ⟨j, by omega⟩) + sqStep (walk ⟨j + 1, by omega⟩) +
      sqStep (walk ⟨j + 2, by omega⟩) + sqStep (walk ⟨j + 3, hj⟩) ≠ 0 := by
  intro hsum
  have hstep (m : ℕ) (hm : m < n) :
      sawPoint walk ⟨m + 1, by omega⟩ =
        sawPoint walk ⟨m, by omega⟩ + sqStep (walk ⟨m, hm⟩) :=
    square_saw_point_succ walk ⟨m, hm⟩
  have hsame : sawPoint walk ⟨j + 4, by omega⟩ = sawPoint walk ⟨j, by omega⟩ := by
    rw [hstep (j + 3) hj, hstep (j + 2) (by omega), hstep (j + 1) (by omega),
      hstep j (by omega)]
    -- Regroup the four increments so the vanishing sum is visible.
    simpa only [add_assoc, add_zero] using
      congrArg (fun displacement => sawPoint walk ⟨j, by omega⟩ + displacement) hsum
  have hindex := congrArg Fin.val (hwalk hsame)
  change j + 4 = j at hindex
  omega

def turnAt {n : ℕ} (walk : Fin (n + 1) → Fin 4) (j : Fin n) : Fin 3 :=
  turnCode (walk j.castSucc) (walk j.succ)

theorem turnAt_decode {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : Fin n) :
    turnStep (walk j.castSucc) (turnAt walk j) = walk j.succ := by
  exact turnStep_turnCode _ _ (square_saw_no_immediate_reversal hwalk j)

/-- The forbidden square can start at any step, including across block boundaries. -/
theorem square_saw_no_three_equal_turns {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : ℕ) (hj : j + 2 < n) (t : Fin 3) (ht : t = 1 ∨ t = 2) :
    ¬ (turnAt walk ⟨j, by omega⟩ = t ∧ turnAt walk ⟨j + 1, by omega⟩ = t ∧
       turnAt walk ⟨j + 2, hj⟩ = t) := by
  rintro ⟨ht0, ht1, ht2⟩
  have hd0 := turnAt_decode hwalk ⟨j, by omega⟩
  have hd1 := turnAt_decode hwalk ⟨j + 1, by omega⟩
  have hd2 := turnAt_decode hwalk ⟨j + 2, hj⟩
  rw [ht0] at hd0
  rw [ht1] at hd1
  rw [ht2] at hd2
  have hlast : j + 3 < n + 1 := by omega
  change turnStep (walk ⟨j, by omega⟩) t = walk ⟨j + 1, by omega⟩ at hd0
  change turnStep (walk ⟨j + 1, by omega⟩) t = walk ⟨j + 2, by omega⟩ at hd1
  change turnStep (walk ⟨j + 2, by omega⟩) t = walk ⟨j + 3, hlast⟩ at hd2
  apply four_step_sum_ne_zero hwalk j hlast
  rw [← hd2, ← hd1, ← hd0]
  exact square_turn_sum _ _ ht

private abbrev TurnTriple := Fin 3 × Fin 3 × Fin 3

private def blockIndex {k : ℕ} (b : Fin k) (r : Fin 3) : Fin (3 * k) :=
  ⟨3 * b.val + r.val, by have := b.isLt; have := r.isLt; omega⟩

private def turnTriple {k : ℕ} (walk : Fin (3 * k + 1) → Fin 4) (b : Fin k) : TurnTriple :=
  (turnAt walk (blockIndex b 0), turnAt walk (blockIndex b 1), turnAt walk (blockIndex b 2))

private theorem turnTriple_ne {k : ℕ} {walk : Fin (3 * k + 1) → Fin 4}
    (hwalk : IsSAW walk) (b : Fin k) (t : Fin 3) (ht : t = 1 ∨ t = 2) :
    turnTriple walk b ≠ (t, t, t) := by
  intro htriple
  have ht0 := congrArg (fun p : TurnTriple => p.1) htriple
  have ht1 := congrArg (fun p : TurnTriple => p.2.1) htriple
  have ht2 := congrArg (fun p : TurnTriple => p.2.2) htriple
  change turnAt walk (blockIndex b 0) = t at ht0
  change turnAt walk (blockIndex b 1) = t at ht1
  change turnAt walk (blockIndex b 2) = t at ht2
  exact square_saw_no_three_equal_turns hwalk (3 * b.val) (by have := b.isLt; omega)
    t ht ⟨ht0, ht1, ht2⟩

private def legalTurnTriples : Finset TurnTriple :=
  (Finset.univ.erase (1, 1, 1)).erase (2, 2, 2)

private theorem legalTurnTriples_card : legalTurnTriples.card = 25 := by
  have hne : ((2, 2, 2) : TurnTriple) ≠ (1, 1, 1) := by decide
  have hmem : ((2, 2, 2) : TurnTriple) ∈ Finset.univ.erase (1, 1, 1) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [legalTurnTriples, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  norm_num [Fintype.card_prod, Fintype.card_fin]

/-- Each block of three relative turns has at most 25 possibilities. -/
theorem square_saw_count_le_four_mul_twenty_five_pow (k : ℕ) :
    sawCount (3 * k + 1) ≤ 4 * 25 ^ k := by
  classical
  let walks := Finset.univ.filter (fun walk : Fin (3 * k + 1) → Fin 4 => IsSAW walk)
  have hw (walk : walks) : IsSAW walk.val := (Finset.mem_filter.mp walk.property).2
  let code (walk : walks) : Fin 4 × (Fin k → legalTurnTriples) :=
    (walk.val 0, fun b => ⟨turnTriple walk.val b, Finset.mem_erase.mpr
      ⟨turnTriple_ne (hw walk) b 2 (Or.inr rfl), Finset.mem_erase.mpr
        ⟨turnTriple_ne (hw walk) b 1 (Or.inl rfl), Finset.mem_univ _⟩⟩⟩)
  have hinj : Function.Injective code := by
    intro walk other heq
    have hfirst : walk.val 0 = other.val 0 := congrArg Prod.fst heq
    have hblocks (b : Fin k) : turnTriple walk.val b = turnTriple other.val b :=
      congrArg (fun c : Fin 4 × (Fin k → legalTurnTriples) => (c.2 b).val) heq
    have hturn (j : Fin (3 * k)) : turnAt walk.val j = turnAt other.val j := by
      let b : Fin k := ⟨j.val / 3, by have := j.isLt; omega⟩
      have hindex (r : Fin 3) (hr : j.val % 3 = r.val) : blockIndex b r = j := by
        apply Fin.ext
        change 3 * (j.val / 3) + r.val = j.val
        omega
      have hrem : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
      rcases hrem with h | h | h
      · have hpart := congrArg (fun p : TurnTriple => p.1) (hblocks b)
        change turnAt walk.val (blockIndex b 0) = turnAt other.val (blockIndex b 0) at hpart
        rwa [hindex 0 h] at hpart
      · have hpart := congrArg (fun p : TurnTriple => p.2.1) (hblocks b)
        change turnAt walk.val (blockIndex b 1) = turnAt other.val (blockIndex b 1) at hpart
        rwa [hindex 1 h] at hpart
      · have hpart := congrArg (fun p : TurnTriple => p.2.2) (hblocks b)
        change turnAt walk.val (blockIndex b 2) = turnAt other.val (blockIndex b 2) at hpart
        rwa [hindex 2 h] at hpart
    have hsteps (m : ℕ) : ∀ j : Fin (3 * k + 1), j.val = m → walk.val j = other.val j := by
      induction m with
      | zero =>
          intro j hj
          have hj0 : j = 0 := Fin.ext hj
          simpa only [hj0] using hfirst
      | succ m ih =>
          intro j hj
          let prev : Fin (3 * k) := ⟨m, by have := j.isLt; omega⟩
          have hnext : prev.succ = j := Fin.ext hj.symm
          have hprev := ih prev.castSucc rfl
          rw [← hnext, ← turnAt_decode (hw walk) prev, ← turnAt_decode (hw other) prev, hprev, hturn]
    apply Subtype.ext
    funext j
    exact hsteps j.val j rfl
  change walks.card ≤ 4 * 25 ^ k
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    legalTurnTriples_card] using Fintype.card_le_of_injective code hinj

/-- The connective constant cubed is at most 25, hence the constant is below 3. -/
theorem square_saw_connective_constant_lt_three :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ^ 3 ≤ 25 ∧ μ < 3 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  obtain ⟨μ, hlower, _, hroot, hpower⟩ := square_saw_connective_constant_le_three
  have hμ : 0 ≤ μ := by linarith
  have hcubed : μ ^ 3 ≤ 25 := by
    by_contra! hlarge
    have hratio : 1 < μ ^ 3 / 25 := (lt_div_iff₀ (by norm_num)).2 (by simpa using hlarge)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 : ℝ) hratio
    have hcount : (sawCount (3 * k + 1) : ℝ) ≤ 4 * 25 ^ k := by
      exact_mod_cast square_saw_count_le_four_mul_twenty_five_pow k
    have hbound := (hpower (3 * k + 1) (by omega)).trans hcount
    rw [pow_succ, pow_mul] at hbound
    have hmul : (μ ^ 3) ^ k * 1 ≤ (μ ^ 3) ^ k * μ :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (pow_nonneg hμ 3) k)
    have hbase : (μ ^ 3) ^ k ≤ 4 * 25 ^ k := by
      simpa only [mul_one] using hmul.trans hbound
    have hrbound : (μ ^ 3 / 25) ^ k ≤ 4 := by
      rw [div_pow]
      exact (div_le_iff₀ (by positivity)).2 hbase
    exact (not_lt_of_ge hrbound) hk
  refine ⟨μ, hlower, hcubed, ?_, hroot, hpower⟩
  by_contra! hge
  have h27 : (3 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
  norm_num at h27
  linarith

end Coelestis.SoftMatter
