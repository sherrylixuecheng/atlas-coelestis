import Coelestis.SoftMatter.SquareSAWTurns
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic

/-!
# A partially directed lower bound for square-lattice walks (PS-04)

Use east, south and north steps. After a vertical step the next step is east or
continues in the same vertical direction. Equal horizontal coordinates force
the intervening steps to be vertical and of one sign. The two states (east and
vertical) have positive weights `1` and `√2 / 2`. If `a` counts continuations
from east and `b` sums the counts from south and north, the recurrences are
`a' = a + b` and `b' = 2 * a + b`. The sum of successor weights is `1 + √2`
times the current weight. Counting from a fictitious initial east step
therefore gives an exponential lower bound for the ordinary walk count.
The exponent `11/32` and the asymptotic amplitude remain open.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- The codes 0, 1, 2 represent east, south, and north, respectively. -/
theorem square_saw_eastward_isSAW {n : ℕ} (word : Fin n → Fin 3)
    (h : ∀ i j : Fin n, j.val = i.val + 1 →
      word i = 0 ∨ word j = 0 ∨ word i = word j) :
    IsSAW (fun i => (word i).succ) := by
  let walk (i : Fin n) : Fin 4 := (word i).succ
  let x (i : Fin (n + 1)) : ℤ := (sawPoint walk i).1
  let y (i : Fin (n + 1)) : ℤ := (sawPoint walk i).2
  let dy (d : Fin 3) : ℤ := (sqStep d.succ).2
  have hx (i : Fin n) : x i.succ = x i.castSucc + (if word i = 0 then 1 else 0) := by
    change (sawPoint walk i.succ).1 = _
    rw [square_saw_point_succ]
    change x i.castSucc + (sqStep (word i).succ).1 = _
    congr 1
    generalize word i = d
    fin_cases d <;> decide
  have hy (i : Fin n) : y i.succ = y i.castSucc + dy (word i) :=
    congrArg Prod.snd (square_saw_point_succ walk i)
  have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr fun i => by
    rw [hx]
    split <;> omega
  have hsep (i j : Fin (n + 1)) (hij : i < j) (heq : x i = x j) : y i ≠ y j := by
    have hijv : i.val < j.val := hij
    have hstep (k : Fin n) (hik : i.val ≤ k.val) (hkj : k.val < j.val) : word k ≠ 0 := by
      have hl : x i ≤ x k.castSucc := hmono (show i ≤ k.castSucc from hik)
      have hr : x k.succ ≤ x j := hmono (show k.succ ≤ j from by
        change k.val + 1 ≤ j.val
        omega)
      intro he
      have hk := hx k
      rw [if_pos he] at hk
      omega
    let first : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hfirst : word first ≠ 0 := hstep first le_rfl hijv
    have hdir (k : ℕ) (hik : i.val ≤ k) (hkj : k < j.val) :
        word ⟨k, by have := j.isLt; omega⟩ = word first := by
      induction k, hik using Nat.le_induction with
      | base => rfl
      | succ k hik ih =>
        let a : Fin n := ⟨k, by have := j.isLt; omega⟩
        let b : Fin n := ⟨k + 1, by have := j.isLt; omega⟩
        rcases h a b rfl with ha | hb | hab
        · exact (hstep a hik (by change k < j.val; omega) ha).elim
        · exact (hstep b (by change i.val ≤ k + 1; omega) hkj hb).elim
        · exact hab.symm.trans (ih (by omega))
    have hpos (k : ℕ) (hik : i.val ≤ k) (hkj : k ≤ j.val) :
        y ⟨k, by have := j.isLt; omega⟩ =
          y i + ((k : ℤ) - i.val) * dy (word first) := by
      induction k, hik using Nat.le_induction with
      | base =>
        have hi : (⟨i.val, by have := i.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        simp [hi]
      | succ k hik ih =>
        let a : Fin n := ⟨k, by have := j.isLt; omega⟩
        change y a.succ = _
        rw [hy a, show word a = word first from hdir k hik (by omega)]
        have hprev : y a.castSucc = y i + ((k : ℤ) - i.val) * dy (word first) :=
          ih (by omega)
        rw [hprev, Nat.cast_succ]
        ring
    have hj := hpos j.val (by omega) le_rfl
    change y j = y i + ((j.val : ℤ) - i.val) * dy (word first) at hj
    have hdy : dy (word first) = -1 ∨ dy (word first) = 1 := by
      generalize he : word first = d at hfirst ⊢
      fin_cases d <;> first | decide | exact (hfirst rfl).elim
    intro hyij
    rcases hdy with hd | hd <;> rw [hd] at hj <;> omega
  change Function.Injective (sawPoint walk)
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hsep i j hij (congrArg Prod.fst heq) (congrArg Prod.snd heq)).elim
  · exact hij
  · exact (hsep j i hji (congrArg Prod.fst heq.symm) (congrArg Prod.snd heq.symm)).elim

private def eastwardChoices (previous : Fin 3) : Finset (Fin 3) :=
  if previous = 0 then {0, 1, 2} else {0, previous}

private def eastwardPrepend (n : ℕ) (d : Fin 3) :
    (Fin n → Fin 3) ↪ (Fin (n + 1) → Fin 3) :=
  ⟨Fin.cons (α := fun _ => Fin 3) d, Fin.cons_right_injective (α := fun _ => Fin 3) d⟩

private def eastwardWords : (n : ℕ) → Fin 3 → Finset (Fin n → Fin 3)
  | 0, _ => {Fin.elim0}
  | n + 1, previous =>
    (eastwardChoices previous).biUnion fun d => (eastwardWords n d).map (eastwardPrepend n d)

private theorem eastwardChoices_legal {previous d : Fin 3} (hd : d ∈ eastwardChoices previous) :
    previous = 0 ∨ d = 0 ∨ previous = d := by
  by_cases hp : previous = 0
  · exact Or.inl hp
  · have he : d = 0 ∨ d = previous := by simpa [eastwardChoices, hp] using hd
    exact Or.inr (he.imp id Eq.symm)

private theorem eastwardWords_legal (n : ℕ) (previous : Fin 3) (word : Fin n → Fin 3)
    (hw : word ∈ eastwardWords n previous) :
    (∀ i : Fin n, i.val = 0 → word i ∈ eastwardChoices previous) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → word i = 0 ∨ word j = 0 ∨ word i = word j) := by
  induction n generalizing previous with
  | zero =>
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rw [eastwardWords, Finset.mem_biUnion] at hw
    obtain ⟨d, hd, hword⟩ := hw
    obtain ⟨tail, htail, rfl⟩ := Finset.mem_map.mp hword
    obtain ⟨hfirst, hlegal⟩ := ih d tail htail
    change (∀ i : Fin (n + 1), i.val = 0 →
      Fin.cons (α := fun _ => Fin 3) d tail i ∈ eastwardChoices previous) ∧ _
    constructor
    · intro i hi
      have hi0 : i = 0 := Fin.ext hi
      simpa only [hi0, Fin.cons_zero] using hd
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          change j.val + 1 = 0 + 1 at hij
          simpa only [eastwardPrepend, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ] using
            eastwardChoices_legal (hfirst j (by omega))
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          change 0 = (i.val + 1) + 1 at hij
          omega
        | succ j =>
          change j.val + 1 = (i.val + 1) + 1 at hij
          simpa only [eastwardPrepend, Function.Embedding.coeFn_mk, Fin.cons_succ] using
            hlegal i j (by omega)

private theorem eastwardWords_card_succ (n : ℕ) (previous : Fin 3) :
    (eastwardWords (n + 1) previous).card =
      ∑ d ∈ eastwardChoices previous, (eastwardWords n d).card := by
  rw [eastwardWords, Finset.card_biUnion]
  · simp only [Finset.card_map]
  · intro d _ e _ hne
    refine Finset.disjoint_left.mpr ?_
    intro word hd he
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hd
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp he
    apply hne
    have hhead := congrArg (fun w : Fin (n + 1) → Fin 3 => w 0) (ha.trans hb.symm)
    simpa only [eastwardPrepend, Function.Embedding.coeFn_mk, Fin.cons_zero] using hhead

private noncomputable def eastwardWeight (state : Fin 3) : ℝ :=
  if state = 0 then 1 else Real.sqrt 2 / 2

private theorem eastwardWeight_step (state : Fin 3) :
    (∑ d ∈ eastwardChoices state, eastwardWeight d) =
      (1 + Real.sqrt 2) * eastwardWeight state := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  fin_cases state
  · change (∑ d ∈ ({0, 1, 2} : Finset (Fin 3)), eastwardWeight d) =
      (1 + Real.sqrt 2) * eastwardWeight 0
    rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton]
    norm_num [eastwardWeight] <;> ring
  · change (∑ d ∈ ({0, 1} : Finset (Fin 3)), eastwardWeight d) =
      (1 + Real.sqrt 2) * eastwardWeight 1
    rw [Finset.sum_insert h01, Finset.sum_singleton]
    norm_num [eastwardWeight] <;> nlinarith only [hsq]
  · change (∑ d ∈ ({0, 2} : Finset (Fin 3)), eastwardWeight d) =
      (1 + Real.sqrt 2) * eastwardWeight 2
    rw [Finset.sum_insert h02, Finset.sum_singleton]
    norm_num [eastwardWeight] <;> nlinarith only [hsq]

private theorem eastwardWords_lower (n : ℕ) (previous : Fin 3) :
    eastwardWeight previous * (1 + Real.sqrt 2) ^ n ≤
      ((eastwardWords n previous).card : ℝ) := by
  induction n generalizing previous with
  | zero =>
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    have hs : Real.sqrt 2 / 2 ≤ 1 := by
      by_contra! h
      nlinarith only [h, hsq, hn, sq_nonneg (Real.sqrt 2 - 2)]
    simp only [pow_zero, mul_one, eastwardWords, Finset.card_singleton, Nat.cast_one]
    unfold eastwardWeight
    split <;> first | exact le_rfl | exact hs
  | succ n ih =>
    rw [eastwardWords_card_succ, Nat.cast_sum, pow_succ]
    calc
      _ = ((1 + Real.sqrt 2) * eastwardWeight previous) * (1 + Real.sqrt 2) ^ n := by ring
      _ = ∑ d ∈ eastwardChoices previous, eastwardWeight d * (1 + Real.sqrt 2) ^ n := by
        rw [← eastwardWeight_step, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun d _ => ih d

/-- The partially directed subfamily supplies an exponential lower bound at every length. -/
theorem square_saw_count_one_add_sqrt_two_pow_le (n : ℕ) :
    (1 + Real.sqrt 2) ^ n ≤ (sawCount n : ℝ) := by
  classical
  let walks := Finset.univ.filter (fun walk : Fin n → Fin 4 => IsSAW walk)
  let encode (word : eastwardWords n 0) : walks :=
    ⟨fun i => (word.val i).succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      square_saw_eastward_isSAW word.val (eastwardWords_legal n 0 word.val word.property).2⟩⟩
  have hinj : Function.Injective encode := by
    intro a b heq
    apply Subtype.ext
    funext i
    exact Fin.succ_injective _ (congrArg (fun w : walks => w.val i) heq)
  have hcard : (eastwardWords n 0).card ≤ sawCount n := by
    change (eastwardWords n 0).card ≤ walks.card
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  have hlower : (1 + Real.sqrt 2) ^ n ≤ ((eastwardWords n 0).card : ℝ) := by
    simpa [eastwardWeight] using eastwardWords_lower n 0
  exact hlower.trans (by exact_mod_cast hcard)

/-- Bounds for the ordinary square-lattice connective constant. -/
theorem square_saw_connective_constant_ge_one_add_sqrt_two :
    ∃ μ : ℝ, 1 + Real.sqrt 2 ≤ μ ∧ μ ≤ 71 / 25 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  obtain ⟨μ, _, hupper, hroot, hpower⟩ :=
    square_saw_connective_constant_le_seventy_one_div_twenty_five
  refine ⟨μ, ge_of_tendsto hroot ((eventually_ne_atTop 0).mono fun n hn => ?_), hupper,
    hroot, hpower⟩
  calc
    1 + Real.sqrt 2 = (((1 + Real.sqrt 2) : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by positivity) hn).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (square_saw_count_one_add_sqrt_two_pow_le n)
      (by positivity)

end Coelestis.SoftMatter
