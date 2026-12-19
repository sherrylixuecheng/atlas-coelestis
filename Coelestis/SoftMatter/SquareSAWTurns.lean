import Coelestis.SoftMatter.SquareSAWBlocks
import Mathlib.Data.List.OfFn

/-!
# A sliding-turn bound for square-lattice self-avoiding walks (PS-04)

Three successive quarter turns in the same direction close a unit square. To forbid
these triples at every position, track whether the last turn was straight, a single
quarter turn, or the second in a same-direction run. The weights 25, 23, 17 bound
one-step growth by 71/25. The first step and the turn word determine the walk, so
this bound on words bounds the connective constant of nearest-neighbour walks.
The argument leaves the scaling exponent and amplitude open.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

-- State 0 is straight, 1 and 2 are single left and right,
-- and 3 and 4 are double left and right.
private def turnState (previous last : Fin 3) : Fin 5 :=
  if last = 0 then 0 else if last = 1 then
    if previous = 1 then 3 else 1
  else
    if previous = 2 then 4 else 2

private def turnChoices (state : Fin 5) : Finset (Fin 3) :=
  if state = 3 then {0, 2} else if state = 4 then {0, 1} else Finset.univ

private def turnNext (state : Fin 5) (turn : Fin 3) : Fin 5 :=
  turnState (if state = 0 then 0 else if state = 1 ∨ state = 3 then 1 else 2) turn

private theorem turnNext_state (a b c : Fin 3) :
    turnNext (turnState a b) c = turnState b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem turnChoices_mem (a b c : Fin 3)
    (h : ∀ t : Fin 3, t = 1 ∨ t = 2 → ¬ (a = t ∧ b = t ∧ c = t)) :
    c ∈ turnChoices (turnState a b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | decide
    | exact (h 1 (Or.inl rfl) ⟨rfl, rfl, rfl⟩).elim
    | exact (h 2 (Or.inr rfl) ⟨rfl, rfl, rfl⟩).elim

private def turnWords : ℕ → Fin 5 → Finset (List (Fin 3))
  | 0, _ => {[]}
  | n + 1, state => (turnChoices state).biUnion fun turn =>
      (turnWords n (turnNext state turn)).image (List.cons turn)

private theorem mem_turnWords (turn : ℕ → Fin 3) (n j : ℕ)
    (h : ∀ k, j ≤ k → k < j + n → ∀ t : Fin 3, t = 1 ∨ t = 2 →
      ¬ (turn k = t ∧ turn (k + 1) = t ∧ turn (k + 2) = t)) :
    List.ofFn (fun i : Fin n => turn (j + i.val + 2)) ∈
      turnWords n (turnState (turn j) (turn (j + 1))) := by
  induction n generalizing j with
  | zero => simp [turnWords]
  | succ n ih =>
    rw [List.ofFn_succ, turnWords, Finset.mem_biUnion]
    refine ⟨turn (j + 2), turnChoices_mem _ _ _ (h j le_rfl (by omega)),
      Finset.mem_image.mpr
        ⟨List.ofFn (fun i : Fin n => turn (j + 1 + i.val + 2)), ?_, ?_⟩⟩
    · rw [turnNext_state]
      exact ih (j + 1) (fun k hk hkn => h k (by omega) (by omega))
    · apply congrArg (List.cons (turn (j + 2)))
      apply congrArg List.ofFn
      funext i
      apply congrArg turn
      change j + 1 + i.val + 2 = j + (i.val + 1) + 2
      omega

private def turnWeight (state : Fin 5) : ℕ :=
  if state = 0 then 25 else if state = 1 ∨ state = 2 then 23 else 17

private theorem turnWeight_step (state : Fin 5) :
    (∑ turn ∈ turnChoices state, 25 * turnWeight (turnNext state turn)) ≤
      71 * turnWeight state := by
  fin_cases state <;> decide

private theorem turnWords_weight_bound (n : ℕ) (state : Fin 5) :
    17 * 25 ^ n * (turnWords n state).card ≤ turnWeight state * 71 ^ n := by
  induction n generalizing state with
  | zero =>
    fin_cases state <;> decide
  | succ n ih =>
    have hcard : (turnWords (n + 1) state).card ≤
        ∑ turn ∈ turnChoices state, (turnWords n (turnNext state turn)).card := by
      rw [turnWords]
      apply Finset.card_biUnion_le.trans
      exact Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (17 * (25 ^ n * 25)) *
          ∑ turn ∈ turnChoices state, (turnWords n (turnNext state turn)).card :=
        Nat.mul_le_mul_left _ hcard
      _ = 25 * ∑ turn ∈ turnChoices state,
          17 * 25 ^ n * (turnWords n (turnNext state turn)).card := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ 25 * ∑ turn ∈ turnChoices state, turnWeight (turnNext state turn) * 71 ^ n :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun turn _ => ih (turnNext state turn))
      _ = (∑ turn ∈ turnChoices state, 25 * turnWeight (turnNext state turn)) * 71 ^ n := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ (71 * turnWeight state) * 71 ^ n := Nat.mul_le_mul_right _ (turnWeight_step state)
      _ = _ := by ring

private theorem turnWord_mem_of_saw {n : ℕ} {walk : Fin (n + 1) → Fin 4} (hwalk : IsSAW walk) :
    List.ofFn (turnAt walk) ∈ turnWords n 0 := by
  let padded : ℕ → Fin 3
    | 0 => 0
    | 1 => 0
    | k + 2 => if hk : k < n then turnAt walk ⟨k, hk⟩ else 0
  have hpadded (k : ℕ) (hk : k < n) : padded (k + 2) = turnAt walk ⟨k, hk⟩ := by
    change (if h : k < n then turnAt walk ⟨k, h⟩ else 0) = _
    exact dif_pos hk
  have hvalid (j : ℕ) (_ : 0 ≤ j) (hj : j < 0 + n) (t : Fin 3) (ht : t = 1 ∨ t = 2) :
      ¬ (padded j = t ∧ padded (j + 1) = t ∧ padded (j + 2) = t) := by
    have ht0 : (0 : Fin 3) ≠ t := by rcases ht with rfl | rfl <;> decide
    rcases j with _ | j
    · exact fun heq => ht0 heq.1
    rcases j with _ | k
    · exact fun heq => ht0 heq.1
    have hk : k + 2 < n := by omega
    have hk0 : k < n := by omega
    have hk1 : k + 1 < n := by omega
    change ¬ (padded (k + 2) = t ∧ padded ((k + 1) + 2) = t ∧ padded ((k + 2) + 2) = t)
    simpa only [hpadded k hk0, hpadded (k + 1) hk1, hpadded (k + 2) hk] using
      square_saw_no_three_equal_turns hwalk k hk t ht
  have hword := mem_turnWords padded n 0 hvalid
  change List.ofFn (fun i : Fin n => padded (0 + i.val + 2)) ∈ turnWords n 0 at hword
  have heq : (fun i : Fin n => padded (0 + i.val + 2)) = turnAt walk := by
    funext i
    simpa only [zero_add] using hpadded i.val i.isLt
  rwa [heq] at hword

/-- The first step has four choices, and the weighted turn count grows at most as 71/25. -/
theorem square_saw_count_sliding_turn_bound (n : ℕ) :
    17 * 25 ^ n * sawCount (n + 1) ≤ 100 * 71 ^ n := by
  classical
  let walks := Finset.univ.filter (fun walk : Fin (n + 1) → Fin 4 => IsSAW walk)
  have hw (walk : walks) : IsSAW walk.val := (Finset.mem_filter.mp walk.property).2
  let code (walk : walks) : Fin 4 × turnWords n 0 :=
    (walk.val 0, ⟨List.ofFn (turnAt walk.val), turnWord_mem_of_saw (hw walk)⟩)
  have hinj : Function.Injective code := by
    intro walk other heq
    have hfirst : walk.val 0 = other.val 0 := congrArg Prod.fst heq
    have hturn : turnAt walk.val = turnAt other.val :=
      List.ofFn_injective (congrArg (fun c : Fin 4 × turnWords n 0 => c.2.val) heq)
    have hsteps (m : ℕ) : ∀ j : Fin (n + 1), j.val = m → walk.val j = other.val j := by
      induction m with
      | zero =>
        intro j hj
        have hj0 : j = 0 := Fin.ext hj
        simpa only [hj0] using hfirst
      | succ m ih =>
        intro j hj
        let prev : Fin n := ⟨m, by have := j.isLt; omega⟩
        have hnext : prev.succ = j := Fin.ext hj.symm
        have hprev := ih prev.castSucc rfl
        rw [← hnext, ← turnAt_decode (hw walk) prev, ← turnAt_decode (hw other) prev,
          hprev, hturn]
    apply Subtype.ext
    funext j
    exact hsteps j.val j rfl
  have hcount : sawCount (n + 1) ≤ 4 * (turnWords n 0).card := by
    change walks.card ≤ _
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective code hinj
  calc
    _ ≤ 17 * 25 ^ n * (4 * (turnWords n 0).card) := Nat.mul_le_mul_left _ hcount
    _ = 4 * (17 * 25 ^ n * (turnWords n 0).card) := by ring
    _ ≤ 4 * (turnWeight 0 * 71 ^ n) := Nat.mul_le_mul_left _ (turnWords_weight_bound n 0)
    _ = _ := by norm_num [turnWeight] <;> ring

/-- The square-lattice connective constant is at most 71/25. -/
theorem square_saw_connective_constant_le_seventy_one_div_twenty_five :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ 71 / 25 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  obtain ⟨μ, hlower, _, _, hroot, hpower⟩ := square_saw_connective_constant_lt_three
  refine ⟨μ, hlower, ?_, hroot, hpower⟩
  by_contra! hlarge
  let bound : ℝ := 71 / 25
  have hb : 0 < bound := by norm_num [bound]
  have hratio : 1 < μ / bound := (lt_div_iff₀ hb).2 (by simpa [bound] using hlarge)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (100 : ℝ) hratio
  have hcount : 17 * (25 : ℝ) ^ n * (sawCount (n + 1) : ℝ) ≤ 100 * 71 ^ n := by
    exact_mod_cast square_saw_count_sliding_turn_bound n
  have hμ : 1 ≤ μ := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hμpow : μ ^ n ≤ μ ^ (n + 1) := by
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ (pow_nonneg hμ0 n)
  have hfactor : (25 : ℝ) ^ n ≤ 17 * 25 ^ n := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 17) (by positivity : 0 ≤ (25 : ℝ) ^ n)
  have hsize : μ ^ n * 25 ^ n ≤ (100 : ℝ) * 71 ^ n := by
    calc
      _ = 25 ^ n * μ ^ n := mul_comm _ _
      _ ≤ (17 * 25 ^ n) * (sawCount (n + 1) : ℝ) :=
        mul_le_mul hfactor (hμpow.trans (hpower (n + 1) (by omega)))
          (pow_nonneg hμ0 n) (by positivity)
      _ ≤ _ := hcount
  have hscaled : μ ^ n ≤ (100 : ℝ) * bound ^ n := by
    have h25 : 0 < (25 : ℝ) ^ n := by positivity
    calc
      μ ^ n ≤ (100 * 71 ^ n) / (25 : ℝ) ^ n := (le_div_iff₀ h25).2 hsize
      _ = 100 * bound ^ n := by simp only [bound, div_pow, mul_div_assoc]
  have hfinal : (μ / bound) ^ n ≤ 100 := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hb n)).2 hscaled
  exact (not_lt_of_ge hfinal) hn

end Coelestis.SoftMatter
