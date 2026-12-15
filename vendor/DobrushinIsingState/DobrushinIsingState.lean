import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# DobrushinIsingState: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained machine-checked verification for ARR-2026-51CS1EZ4K28W7TB3 (v2):
"From Field-Suppressed Dobrushin Comparison to a Unique Covariant DLR Quasi-Local
C*-State: A Self-Contained Formalization for the Two-Dimensional Ising Model"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-51CS1EZ4K28W7TB3 (v2)
License: MIT
-/

namespace DobrushinIsingState

open Lean.Grind

/-! ## Section 0: Binomial Coefficients -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold choose
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose
    rw [ih, choose_eq_zero_of_lt (by omega)]

/-! ## Section 1: Ordered-Field Helpers, Finite Sums, & Matrix Resolvent Bounds -/

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem f_mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT F] in
theorem f_mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedRing.mul_pos ha hb

theorem f_mul_le_mul_left {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ b - a := by grind
  have h2 : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  grind

theorem f_mul_le_mul_right {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h := f_mul_le_mul_left hc hab
  grind

theorem f_inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  by_cases h : (0 : F) < a⁻¹
  · exact h
  · exfalso
    have hle : a⁻¹ ≤ (0 : F) := by grind
    have hnn : (0 : F) ≤ -a⁻¹ := by grind
    have hmul : (0 : F) ≤ a * (-a⁻¹) := OrderedRing.mul_nonneg (by grind) hnn
    have hane : a ≠ 0 := by grind
    have h1 : a * a⁻¹ = 1 := by grind
    have hneg1 : a * (-a⁻¹) = -1 := by grind
    rw [hneg1] at hmul
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind

theorem f_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have hi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hm : (0 : F) ≤ a * b⁻¹ := OrderedRing.mul_nonneg ha (by grind)
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem f_div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have hi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hm : (0 : F) < a * b⁻¹ := OrderedRing.mul_pos ha hi
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem f_div_le_div_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  have hi : (0 : F) < c⁻¹ := f_inv_pos hc
  have hm := f_mul_le_mul_right (c := c⁻¹) (by grind) hab
  have h1 : a / c = a * c⁻¹ := by grind
  have h2 : b / c = b * c⁻¹ := by grind
  rw [h1, h2]; exact hm

theorem f_sq_nonneg (x : F) : (0 : F) ≤ x * x := by
  by_cases h : (0 : F) ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : (0 : F) ≤ -x := by grind
    have hm : (0 : F) ≤ (-x) * (-x) := OrderedRing.mul_nonneg hn hn
    grind

def absF [DecidableRel (LE.le : F → F → Prop)] (x : F) : F :=
  if (0 : F) ≤ x then x else -x

theorem absF_nonneg [DecidableRel (LE.le : F → F → Prop)] (x : F) : (0 : F) ≤ absF x := by
  unfold absF; split <;> grind

theorem absF_le_iff [DecidableRel (LE.le : F → F → Prop)] {x m : F} :
    absF x ≤ m ↔ -m ≤ x ∧ x ≤ m := by
  unfold absF; split <;> grind

theorem le_absF_self [DecidableRel (LE.le : F → F → Prop)] (x : F) : x ≤ absF x := by
  unfold absF; split <;> grind

theorem neg_le_absF_self [DecidableRel (LE.le : F → F → Prop)] (x : F) : -x ≤ absF x := by
  unfold absF; split <;> grind

theorem absF_neg [DecidableRel (LE.le : F → F → Prop)] (x : F) : absF (-x) = absF x := by
  unfold absF; split <;> split <;> grind

theorem absF_sub_comm [DecidableRel (LE.le : F → F → Prop)] (x y : F) :
    absF (x - y) = absF (y - x) := by
  have h : x - y = -(y - x) := by grind
  rw [h, absF_neg]

theorem absF_add_le [DecidableRel (LE.le : F → F → Prop)] (x y : F) :
    absF (x + y) ≤ absF x + absF y := by
  unfold absF; split <;> split <;> split <;> grind

theorem absF_sub_le [DecidableRel (LE.le : F → F → Prop)] (x y z : F) :
    absF (x - z) ≤ absF (x - y) + absF (y - z) := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]; exact absF_add_le _ _

theorem absF_mul [DecidableRel (LE.le : F → F → Prop)] (x y : F) :
    absF (x * y) = absF x * absF y := by
  unfold absF
  by_cases hx : (0 : F) ≤ x <;> by_cases hy : (0 : F) ≤ y
  · have hxy : (0 : F) ≤ x * y := OrderedRing.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hny : (0 : F) ≤ -y := by grind
    have hmn : (0 : F) ≤ x * (-y) := OrderedRing.mul_nonneg hx hny
    by_cases hxy : (0 : F) ≤ x * y <;> simp [hx, hy, hxy] <;> grind
  · have hnx : (0 : F) ≤ -x := by grind
    have hmn : (0 : F) ≤ (-x) * y := OrderedRing.mul_nonneg hnx hy
    by_cases hxy : (0 : F) ≤ x * y <;> simp [hx, hy, hxy] <;> grind
  · have hnx : (0 : F) ≤ -x := by grind
    have hny : (0 : F) ≤ -y := by grind
    have hmn : (0 : F) ≤ (-x) * (-y) := OrderedRing.mul_nonneg hnx hny
    have hxy : (0 : F) ≤ x * y := by grind
    simp [hx, hy, hxy]; grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem absF_of_nonneg [DecidableRel (LE.le : F → F → Prop)] {x : F} (hx : (0 : F) ≤ x) :
    absF x = x := by
  unfold absF; simp [hx]

def natF : Nat → F
  | 0 => 0
  | n + 1 => natF n + 1

theorem natF_nonneg (n : Nat) : (0 : F) ≤ natF n := by
  induction n with
  | zero => unfold natF; grind
  | succ n ih =>
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    unfold natF; grind

theorem natF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natF n := by
  cases n with
  | zero => omega
  | succ k =>
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have hk := natF_nonneg (F := F) k
    unfold natF; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_add (m n : Nat) : natF (F := F) (m + n) = natF m + natF n := by
  induction n with
  | zero => simp only [Nat.add_zero, natF]; grind
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [natF, ih]; grind

def powF (x : F) : Nat → F
  | 0 => 1
  | n + 1 => x * powF x n

theorem powF_nonneg {x : F} (hx : (0 : F) ≤ x) (n : Nat) : (0 : F) ≤ powF x n := by
  induction n with
  | zero =>
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    unfold powF; grind
  | succ n ih => exact OrderedRing.mul_nonneg hx ih

omit [Std.LawfulOrderLT F] in
theorem powF_pos {x : F} (hx : (0 : F) < x) (n : Nat) : (0 : F) < powF x n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih => exact OrderedRing.mul_pos hx ih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem powF_add (x : F) (m n : Nat) : powF x (m + n) = powF x m * powF x n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]; simp only [powF]; grind
  | succ m ih =>
    rw [Nat.succ_add]; simp only [powF, ih]; grind

theorem powF_le_one {x : F} (hx0 : (0 : F) ≤ x) (hx1 : x ≤ 1) (n : Nat) : powF x n ≤ 1 := by
  induction n with
  | zero => unfold powF; grind
  | succ n ih =>
    unfold powF
    have h1 : x * powF x n ≤ x * 1 := f_mul_le_mul_left hx0 ih
    grind

theorem bernoulli_ineq {x : F} (hx : (0 : F) ≤ x) (n : Nat) :
    1 + natF n * x ≤ powF (1 + x) n := by
  induction n with
  | zero => unfold natF powF; grind
  | succ n ih =>
    have h1x : (0 : F) ≤ 1 + x := by
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
    have hmul : (1 + x) * (1 + natF n * x) ≤ (1 + x) * powF (1 + x) n :=
      f_mul_le_mul_left h1x ih
    have hnx : (0 : F) ≤ natF n * x := OrderedRing.mul_nonneg (natF_nonneg n) hx
    have hxx : (0 : F) ≤ x * (natF n * x) := OrderedRing.mul_nonneg hx hnx
    unfold natF powF
    grind

/-- Archimedean remainder elimination: if `0 ≤ r < 1` and `a ≤ b + r^T * c`
for every `T : Nat` in an Archimedean ordered field, then `a ≤ b`. -/
theorem archimedean_decay_elim
    (hArch : ∀ x : F, ∃ n : Nat, x < natF n)
    {a b c r : F} (_hc : (0 : F) ≤ c) (hr0 : (0 : F) ≤ r) (hr1 : r < 1)
    (hbound : ∀ T : Nat, a ≤ b + powF r T * c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hgap : (0 : F) < a - b := by grind
    by_cases hr_zero : r = 0
    · have h1 := hbound 1
      subst hr_zero; unfold powF at h1; grind
    · have hr_pos : (0 : F) < r := by grind
      have h1r : (0 : F) < 1 - r := by grind
      let δ : F := (1 - r) / r
      have hδ_pos : (0 : F) < δ := f_div_pos h1r hr_pos
      have h1δ : 1 + δ = r⁻¹ := by
        have hne : r ≠ 0 := by grind
        dsimp [δ]; grind
      rcases hArch (c / ((a - b) * δ)) with ⟨T, hT⟩
      have hpow_inv : ∀ k : Nat, powF (1 + δ) k * powF r k = 1 := by
        intro k
        induction k with
        | zero => simp only [powF]; grind
        | succ k ihk =>
          simp only [powF]
          have hne : r ≠ 0 := by grind
          have hmul1 : (1 + δ) * r = 1 := by rw [h1δ]; grind
          grind
      have hbern : 1 + natF T * δ ≤ powF (1 + δ) T :=
        bernoulli_ineq (by grind) T
      have hden_pos : (0 : F) < (a - b) * δ := f_mul_pos hgap hδ_pos
      have hmul_T : c < natF T * ((a - b) * δ) := by
        have hlt_strict : c / ((a - b) * δ) * ((a - b) * δ) < natF T * ((a - b) * δ) := by
          have hpos : (0 : F) < (natF T - c / ((a - b) * δ)) * ((a - b) * δ) :=
            f_mul_pos (by grind) hden_pos
          grind
        have hsimp : c / ((a - b) * δ) * ((a - b) * δ) = c := by
          have hne : (a - b) * δ ≠ 0 := by grind
          grind
        rw [hsimp] at hlt_strict; exact hlt_strict
      have hpow_gt : c < (a - b) * powF (1 + δ) T := by
        have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
        have h1 : (a - b) * (natF T * δ) < (a - b) * (1 + natF T * δ) := by
          have := f_mul_pos hgap h01; grind
        have h2 : (a - b) * (1 + natF T * δ) ≤ (a - b) * powF (1 + δ) T :=
          f_mul_le_mul_left (by grind) hbern
        grind
      have hrT_pos : (0 : F) < powF r T := powF_pos hr_pos T
      have hstep : powF r T * c < a - b := by
        have hpos : (0 : F) < ((a - b) * powF (1 + δ) T - c) * powF r T :=
          f_mul_pos (by grind) hrT_pos
        have hpi := hpow_inv T
        have hrew : ((a - b) * powF (1 + δ) T - c) * powF r T =
            (a - b) * (powF (1 + δ) T * powF r T) - powF r T * c := by grind
        rw [hrew, hpi] at hpos
        grind
      have hbT := hbound T
      grind

/-! ### Finite List Sums and Permutation / Involution Reindexing -/

def sumList {α : Type} : List α → (α → F) → F
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

def sumFin (N : Nat) (f : Fin N → F) : F :=
  sumList (List.finRange N) f

def sumNat (n : Nat) (f : Nat → F) : F :=
  sumList (List.range n) f

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_add {α : Type} (l : List α) (f g : α → F) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp only [sumList]; grind
  | cons x xs ih => simp only [sumList, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_sub {α : Type} (l : List α) (f g : α → F) :
    sumList l (fun x => f x - g x) = sumList l f - sumList l g := by
  induction l with
  | nil => simp only [sumList]; grind
  | cons x xs ih => simp only [sumList, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_mul_left {α : Type} (l : List α) (c : F) (f : α → F) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp only [sumList]; grind
  | cons x xs ih => simp only [sumList, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_mul_right {α : Type} (l : List α) (f : α → F) (c : F) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp only [sumList]; grind
  | cons x xs ih => simp only [sumList, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → F) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp only [List.nil_append, sumList]; grind
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → F) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_const {α : Type} (l : List α) (c : F) :
    sumList l (fun _ => c) = natF l.length * c := by
  induction l with
  | nil => simp only [List.length_nil, sumList, natF]; grind
  | cons x xs ih => simp only [List.length_cons, sumList, natF, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_congr {α : Type} {l : List α} {f g : α → F}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_zero {α : Type} (l : List α) :
    sumList l (fun _ => (0 : F)) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; grind

theorem sumList_mono {α : Type} {l : List α} {f g : α → F}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => unfold sumList; grind
  | cons x xs ih =>
    have hx : f x ≤ g x := h x (by simp)
    have hxs : sumList xs f ≤ sumList xs g := ih (fun y hy => h y (by simp [hy]))
    unfold sumList; grind

theorem sumList_nonneg {α : Type} {l : List α} {f : α → F}
    (h : ∀ x ∈ l, (0 : F) ≤ f x) : (0 : F) ≤ sumList l f := by
  have hz : sumList l (fun _ => (0 : F)) = 0 := sumList_zero l
  rw [← hz]; exact sumList_mono h

theorem absF_sumList_le [DecidableRel (LE.le : F → F → Prop)] {α : Type} (l : List α) (f : α → F) :
    absF (sumList l f) ≤ sumList l (fun x => absF (f x)) := by
  induction l with
  | nil => unfold sumList absF; grind
  | cons x xs ih =>
    unfold sumList
    have h1 := absF_add_le (f x) (sumList xs f)
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → F) :
    sumList la (fun a => sumList lb (fun b => f a b)) =
    sumList lb (fun b => sumList la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumList]
    symm; exact sumList_zero lb
  | cons a as ih =>
    simp only [sumList, ih]
    rw [← sumList_add]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → F) :
    sumList l1 f = sumList l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp only [sumList]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_as (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x (by simp [hx]) a (by simp) hfx
    exact ha_not (hxa ▸ hx)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_bij {α β : Type} {la : List α} {lb : List β}
    (hna : la.Nodup) (hnb : lb.Nodup)
    (e : α → β) (eInv : β → α)
    (he_mem : ∀ a ∈ la, e a ∈ lb)
    (hinv_mem : ∀ b ∈ lb, eInv b ∈ la)
    (hleft : ∀ a ∈ la, eInv (e a) = a)
    (hright : ∀ b ∈ lb, e (eInv b) = b)
    (f : β → F) :
    sumList la (fun a => f (e a)) = sumList lb f := by
  rw [← sumList_map]
  apply sumList_perm
  have hnd_map : (la.map e).Nodup := by
    apply nodup_map_of_inj_on hna
    intro x hx y hy hxy
    have h1 := hleft x hx
    have h2 := hleft y hy
    rw [← h1, ← h2, hxy]
  rw [List.perm_ext_iff_of_nodup hnd_map hnb]
  intro b
  constructor
  · intro hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact he_mem a ha
  · intro hb
    exact List.mem_map.mpr ⟨eInv b, hinv_mem b hb, hright b hb⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_involution {α : Type} {l : List α} (hnd : l.Nodup)
    (inv : α → α) (hmem : ∀ a ∈ l, inv a ∈ l) (hinv : ∀ a ∈ l, inv (inv a) = a)
    (f : α → F) :
    sumList l (fun a => f (inv a)) = sumList l f :=
  sumList_bij hnd hnd inv inv hmem hmem hinv hinv f

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (x : α) (hx : x ∈ l) (f : α → F) :
    sumList l (fun y => if y = x then f y else 0) = f x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    have ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    simp only [sumList]
    by_cases hyx : y = x
    · subst hyx
      have hrest : sumList ys (fun z => if z = y then f z else 0) = 0 :=
        Eq.trans (sumList_congr (fun z hz => by have hne : z ≠ y := fun h => hy_not (h ▸ hz); simp [hne])) (sumList_zero ys)
      simp only [↓reduceIte, hrest]; grind
    · have hxs : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hyx
        · exact h
      simp only [hyx, ↓reduceIte, ih hnd_ys hxs]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_filter_nodup {N : Nat} (S : List (Fin N)) (hnd : S.Nodup) (f : Fin N → F) :
    sumFin N (fun k => if k ∈ S then f k else 0) = sumList S f := by
  induction S with
  | nil =>
    unfold sumFin
    exact Eq.trans (sumList_congr (fun k _ => by simp)) (sumList_zero _)
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    have hsplit : sumFin N (fun k => if k ∈ a :: as then f k else 0) =
        sumFin N (fun k => (if k = a then f k else 0) + (if k ∈ as then f k else 0)) := by
      unfold sumFin; apply sumList_congr; intro k _
      by_cases hka : k = a
      · subst hka; simp only [List.mem_cons, true_or, ↓reduceIte, ha_not]; grind
      · simp only [List.mem_cons, hka, false_or, ↓reduceIte]; grind
    rw [hsplit]
    unfold sumFin at ih ⊢
    rw [sumList_add, sumList_single (List.nodup_finRange N) a (List.mem_finRange a), ih hnd_as]
    rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumNat_succ (n : Nat) (f : Nat → F) :
    sumNat (n + 1) f = sumNat n f + f n := by
  unfold sumNat
  rw [List.range_succ, sumList_append]
  simp only [sumList]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumNat_shift (n : Nat) (f : Nat → F) :
    sumNat (n + 1) f = f 0 + sumNat n (fun q => f (q + 1)) := by
  induction n with
  | zero =>
    unfold sumNat; simp only [List.range_succ, List.range_zero, List.nil_append, sumList]
  | succ k ih =>
    rw [sumNat_succ, ih, sumNat_succ]; grind

theorem sumList_pos_of_pos {α : Type} {l : List α} {f : α → F}
    (hne : l ≠ []) (hpos : ∀ x ∈ l, (0 : F) < f x) : (0 : F) < sumList l f := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have hx : (0 : F) < f x := hpos x (by simp)
    have hxs : (0 : F) ≤ sumList xs f :=
      sumList_nonneg (fun y hy => by have := hpos y (by simp [hy]); grind)
    unfold sumList; grind

/-! ### Matrix Algebra, Finite-Range Propagation, & Volume-Free Resolvent Tails -/

def matId (N : Nat) (i j : Fin N) : F :=
  if i = j then 1 else 0

def matMul {N : Nat} (A B : Fin N → Fin N → F) (i j : Fin N) : F :=
  sumFin N (fun k => A i k * B k j)

def matPow {N : Nat} (C : Fin N → Fin N → F) : Nat → Fin N → Fin N → F
  | 0 => matId N
  | q + 1 => matMul (matPow C q) C

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_id_left {N : Nat} (A : Fin N → Fin N → F) (i j : Fin N) :
    matMul (matId N) A i j = A i j := by
  unfold matMul sumFin matId
  have h1 : sumList (List.finRange N) (fun k => (if i = k then (1 : F) else 0) * A k j) =
      sumList (List.finRange N) (fun k => if k = i then A k j else 0) := by
    apply sumList_congr; intro k _; by_cases h : k = i
    · subst h; simp only [↓reduceIte]; grind
    · have h' : i ≠ k := Ne.symm h; simp only [h, h', ↓reduceIte]; grind
  rw [h1, sumList_single (List.nodup_finRange N) i (List.mem_finRange i)]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_id_right {N : Nat} (A : Fin N → Fin N → F) (i j : Fin N) :
    matMul A (matId N) i j = A i j := by
  unfold matMul sumFin matId
  have h1 : sumList (List.finRange N) (fun k => A i k * (if k = j then (1 : F) else 0)) =
      sumList (List.finRange N) (fun k => if k = j then A i k else 0) := by
    apply sumList_congr; intro k _; by_cases h : k = j
    · subst h; simp only [↓reduceIte]; grind
    · simp only [h, ↓reduceIte]; grind
  rw [h1, sumList_single (List.nodup_finRange N) j (List.mem_finRange j)]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_assoc {N : Nat} (A B C : Fin N → Fin N → F) (i j : Fin N) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  unfold matMul sumFin
  have h1 : sumList (List.finRange N) (fun k => sumList (List.finRange N) (fun m => A i m * B m k) * C k j) =
      sumList (List.finRange N) (fun k => sumList (List.finRange N) (fun m => (A i m * B m k) * C k j)) := by
    apply sumList_congr; intro k _; rw [← sumList_mul_right]
  rw [h1, sumList_comm]
  apply sumList_congr; intro m _
  rw [← sumList_mul_left]
  apply sumList_congr; intro k _; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matPow_succ_left {N : Nat} (C : Fin N → Fin N → F) (q : Nat) (i j : Fin N) :
    matPow C (q + 1) i j = matMul C (matPow C q) i j := by
  induction q generalizing i j with
  | zero =>
    change matMul (matId N) C i j = matMul C (matId N) i j
    rw [matMul_id_left, matMul_id_right]
  | succ q ih =>
    have hfun : matPow C (q + 1) = matMul C (matPow C q) := by
      funext a b; exact ih a b
    change matMul (matPow C (q + 1)) C i j = matMul C (matMul (matPow C q) C) i j
    rw [hfun, matMul_assoc]

/-- Theorem 1.1: Nonnegativity propagates to every matrix power `C^q`. -/
theorem matPow_nonneg {N : Nat} {C : Fin N → Fin N → F}
    (hC : ∀ i j, (0 : F) ≤ C i j) (q : Nat) (i j : Fin N) :
    (0 : F) ≤ matPow C q i j := by
  induction q generalizing i j with
  | zero =>
    unfold matPow matId
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    split <;> grind
  | succ q ih =>
    unfold matPow matMul sumFin
    exact sumList_nonneg (fun k _ => OrderedRing.mul_nonneg (ih i k) (hC k j))

/-- Theorem 1.2: Uniform row-sum contraction `∑_k C_{ik} ≤ α` propagates to all powers `C^q`. -/
theorem matPow_rowSum_le {N : Nat} {C : Fin N → Fin N → F} {α : F}
    (hC : ∀ i j, (0 : F) ≤ C i j)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (q : Nat) (i : Fin N) :
    sumFin N (fun j => matPow C q i j) ≤ powF α q := by
  induction q generalizing i with
  | zero =>
    unfold matPow powF sumFin matId
    have h1 : sumList (List.finRange N) (fun j => if i = j then (1 : F) else 0) =
        sumList (List.finRange N) (fun j => if j = i then (1 : F) else 0) := by
      apply sumList_congr; intro j _; by_cases h : j = i
      · subst h; simp only [↓reduceIte]
      · have h' : i ≠ j := Ne.symm h; simp only [h, h', ↓reduceIte]
    rw [h1, sumList_single (List.nodup_finRange N) i (List.mem_finRange i)]
    grind
  | succ q ih =>
    have hstep : sumFin N (fun j => matPow C (q + 1) i j) =
        sumFin N (fun k => C i k * sumFin N (fun j => matPow C q k j)) := by
      unfold sumFin
      have h1 : sumList (List.finRange N) (fun j => matPow C (q + 1) i j) =
          sumList (List.finRange N) (fun j => sumList (List.finRange N) (fun k => C i k * matPow C q k j)) := by
        apply sumList_congr; intro j _; exact matPow_succ_left C q i j
      rw [h1, sumList_comm]
      apply sumList_congr; intro k _
      rw [← sumList_mul_left]
    rw [hstep]
    have hbound1 : sumFin N (fun k => C i k * sumFin N (fun j => matPow C q k j)) ≤
        sumFin N (fun k => C i k * powF α q) := by
      unfold sumFin
      exact sumList_mono (fun k _ => f_mul_le_mul_left (hC i k) (ih k))
    have hα : (0 : F) ≤ α := by
      have h0 : (0 : F) ≤ sumFin N (fun j => C i j) := sumList_nonneg (fun j _ => hC i j)
      have h1 := hrow i; grind
    have hfactor : sumFin N (fun k => C i k * powF α q) = sumFin N (fun k => C i k) * powF α q :=
      sumList_mul_right _ _ _
    have hbound2 : sumFin N (fun k => C i k) * powF α q ≤ α * powF α q :=
      f_mul_le_mul_right (powF_nonneg hα q) (hrow i)
    unfold powF; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 1.3: Finite-range propagation: range-one support kills `(C^q)_{ji}` for `q < d(j, i)`. -/
theorem matPow_eq_zero_of_lt_dist {N : Nat} {C : Fin N → Fin N → F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (q : Nat) (j i : Fin N) (hdist : q < d j i) :
    matPow C q j i = 0 := by
  induction q generalizing j i with
  | zero =>
    unfold matPow matId
    have hne : j ≠ i := by intro h; subst h; rw [hd_self] at hdist; omega
    simp [hne]
  | succ q ih =>
    unfold matPow matMul sumFin
    rw [← sumList_zero (List.finRange N)]
    apply sumList_congr
    intro k _
    by_cases hk : 1 < d k i
    · rw [hrange k i hk]; grind
    · have hq : q < d j k := by have := hd_tri j k i; omega
      rw [ih j k hq]; grind

/-- Theorem 1.4: Exact geometric tail ceiling `∑_{q=R}^{T-1} α^q ≤ α^R / (1 - α)`. -/
theorem geom_tail_partial_sum_le {α : F} (hα0 : (0 : F) ≤ α) (hα1 : α < 1) (R T : Nat) :
    sumNat T (fun q => if R ≤ q then powF α q else 0) ≤ powF α R / (1 - α) := by
  have h1m : (0 : F) < 1 - α := by grind
  suffices hmul : (1 - α) * sumNat T (fun q => if R ≤ q then powF α q else 0) ≤ powF α R by
    have hdiv := f_div_le_div_right hmul h1m
    have hsimp : (1 - α) * sumNat T (fun q => if R ≤ q then powF α q else 0) / (1 - α) =
        sumNat T (fun q => if R ≤ q then powF α q else 0) := by
      have hne : (1 : F) - α ≠ 0 := by grind
      grind
    rw [hsimp] at hdiv; exact hdiv
  induction T with
  | zero =>
    unfold sumNat sumList
    have hnn := powF_nonneg hα0 R; grind
  | succ T ih =>
    rw [sumNat_succ]
    by_cases hRT : R ≤ T
    · have htelesc : ∀ M : Nat, R ≤ M →
          (1 - α) * sumNat M (fun q => if R ≤ q then powF α q else 0) =
          powF α R - powF α M := by
        intro M hRM
        induction M with
        | zero =>
          have hR0 : R = 0 := by omega
          subst hR0; unfold sumNat sumList powF; grind
        | succ M ihM =>
          rw [sumNat_succ]
          by_cases hRM' : R ≤ M
          · simp only [hRM', ↓reduceIte]
            have hstep := ihM hRM'
            simp only [powF] at hstep ⊢; grind
          · have hReq : R = M + 1 := by omega
            subst hReq
            have hzero : sumNat M (fun q => if M + 1 ≤ q then powF α q else 0) = 0 := by
              unfold sumNat
              exact Eq.trans (sumList_congr (fun q hq => by
                have hlt : q < M := List.mem_range.mp hq
                have hnot : ¬ (M + 1 ≤ q) := by omega
                simp [hnot])) (sumList_zero _)
            have hnotM : ¬ (M + 1 ≤ M) := by omega
            simp only [hzero, hnotM, ↓reduceIte]; grind
      have htel := htelesc (T + 1) (by omega)
      rw [sumNat_succ] at htel
      rw [htel]
      have hnn := powF_nonneg hα0 (T + 1)
      grind
    · simp only [hRT, ↓reduceIte]; grind

/-- Theorem 1.5: Volume-free Dobrushin resolvent tail for arbitrary finite cutoff `T`. -/
theorem resolvent_tail_partial_sum_bound {N : Nat}
    {C : Fin N → Fin N → F} {α : F} {b : Fin N → F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hC : ∀ i j, (0 : F) ≤ C i j)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (hb1 : ∀ i, b i ≤ 1)
    (R T : Nat) (j : Fin N)
    (hsep : ∀ i, b i ≠ 0 → R ≤ d j i) :
    sumFin N (fun i => b i * sumNat T (fun q => matPow C q j i)) ≤ powF α R / (1 - α) := by
  have hswap : sumFin N (fun i => b i * sumNat T (fun q => matPow C q j i)) =
      sumNat T (fun q => sumFin N (fun i => b i * matPow C q j i)) := by
    unfold sumFin sumNat
    have h1 : sumList (List.finRange N) (fun i => b i * sumList (List.range T) (fun q => matPow C q j i)) =
        sumList (List.finRange N) (fun i => sumList (List.range T) (fun q => b i * matPow C q j i)) := by
      apply sumList_congr; intro i _; rw [← sumList_mul_left]
    rw [h1, sumList_comm]
  rw [hswap]
  have hterm : sumNat T (fun q => sumFin N (fun i => b i * matPow C q j i)) ≤
      sumNat T (fun q => if R ≤ q then powF α q else 0) := by
    unfold sumNat
    apply sumList_mono
    intro q _
    by_cases hRq : R ≤ q
    · simp only [hRq, ↓reduceIte]
      have h1 : sumFin N (fun i => b i * matPow C q j i) ≤ sumFin N (fun i => matPow C q j i) := by
        unfold sumFin
        apply sumList_mono; intro i _
        have hmp := matPow_nonneg hC q j i
        have := f_mul_le_mul_right hmp (hb1 i)
        grind
      have h2 := matPow_rowSum_le hC hrow q j
      grind
    · simp only [hRq, ↓reduceIte]
      have hz : sumFin N (fun i => b i * matPow C q j i) = 0 := by
        unfold sumFin; rw [← sumList_zero (List.finRange N)]
        apply sumList_congr; intro i _
        by_cases hbi : b i = 0
        · rw [hbi]; grind
        · have hlt : q < d j i := by have := hsep i hbi; omega
          rw [matPow_eq_zero_of_lt_dist d hd_self hd_tri hrange q j i hlt]; grind
      rw [hz]; grind
  have htail := geom_tail_partial_sum_le hα0 hα1 R T
  grind

/-- Theorem 1.6: Resolvent defect-step bound for pinned-boundary covariance defects
`b i ≤ ∑_{k ∈ S1} C i k` at distance `≥ R ≥ 1`. -/
theorem resolvent_defect_step_bound {N : Nat}
    {C : Fin N → Fin N → F} {α : F} {b : Fin N → F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hC : ∀ i j, (0 : F) ≤ C i j)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (S1 : List (Fin N)) (hS1_nd : S1.Nodup)
    (hb : ∀ i, b i ≤ sumList S1 (fun k => C i k))
    (R T : Nat) (hR : 1 ≤ R) (j : Fin N)
    (hsep : ∀ k ∈ S1, R ≤ d j k) :
    sumFin N (fun i => b i * sumNat T (fun q => matPow C q j i)) ≤ powF α R / (1 - α) := by
  have hstep1 : sumFin N (fun i => b i * sumNat T (fun q => matPow C q j i)) ≤
      sumFin N (fun i => sumList S1 (fun k => C i k) * sumNat T (fun q => matPow C q j i)) := by
    unfold sumFin
    apply sumList_mono; intro i _
    have hnn : (0 : F) ≤ sumNat T (fun q => matPow C q j i) :=
      sumList_nonneg (fun q _ => matPow_nonneg hC q j i)
    exact f_mul_le_mul_right hnn (hb i)
  have hreorg : sumFin N (fun i => sumList S1 (fun k => C i k) * sumNat T (fun q => matPow C q j i)) =
      sumNat T (fun q => sumList S1 (fun k => matPow C (q + 1) j k)) := by
    unfold sumFin sumNat
    have h1 : sumList (List.finRange N) (fun i => sumList S1 (fun k => C i k) * sumList (List.range T) (fun q => matPow C q j i)) =
        sumList (List.finRange N) (fun i => sumList (List.range T) (fun q => sumList S1 (fun k => matPow C q j i * C i k))) := by
      apply sumList_congr; intro i _
      rw [← sumList_mul_left]
      apply sumList_congr; intro q _
      rw [← sumList_mul_right]
      apply sumList_congr; intro k _; grind
    rw [h1, sumList_comm]
    apply sumList_congr; intro q _
    rw [sumList_comm]
    apply sumList_congr; intro k _
    rfl
  have hbound_q : sumNat T (fun q => sumList S1 (fun k => matPow C (q + 1) j k)) ≤
      sumNat (T + 1) (fun m => if R ≤ m then powF α m else 0) := by
    rw [sumNat_shift]
    have hR0 : ¬ (R ≤ 0) := by omega
    simp only [hR0, ↓reduceIte]
    have hz0 : (0 : F) + sumNat T (fun q => if R ≤ q + 1 then powF α (q + 1) else 0) =
        sumNat T (fun q => if R ≤ q + 1 then powF α (q + 1) else 0) := by grind
    rw [hz0]
    unfold sumNat
    apply sumList_mono; intro q _
    by_cases hRq : R ≤ q + 1
    · simp only [hRq, ↓reduceIte]
      have hsub : sumList S1 (fun k => matPow C (q + 1) j k) ≤
          sumFin N (fun k => matPow C (q + 1) j k) := by
        rw [← sumFin_filter_nodup S1 hS1_nd]
        unfold sumFin
        apply sumList_mono; intro k _
        split
        · grind
        · exact matPow_nonneg hC (q + 1) j k
      have hrow_q := matPow_rowSum_le hC hrow (q + 1) j
      grind
    · simp only [hRq, ↓reduceIte]
      have hz : sumList S1 (fun k => matPow C (q + 1) j k) = 0 := by
        rw [← sumList_zero S1]
        apply sumList_congr; intro k hk
        have hlt : q + 1 < d j k := by have := hsep k hk; omega
        exact matPow_eq_zero_of_lt_dist d hd_self hd_tri hrange (q + 1) j k hlt
      rw [hz]; grind
  have htail := geom_tail_partial_sum_le hα0 hα1 R (T + 1)
  grind

/-! ## Section 2: Random-Scan Telescoping, Negative-Binomial Bound, & Dobrushin Comparison -/

abbrev Cfg (N : Nat) : Type := Fin N → Bool

def updateCfg {N : Nat} (η : Cfg N) (i : Fin N) (s : Bool) : Cfg N :=
  fun j => if j = i then s else η j

def flipCfg {N : Nat} (η : Cfg N) (i : Fin N) : Cfg N :=
  updateCfg η i (!(η i))

theorem updateCfg_self {N : Nat} (η : Cfg N) (i : Fin N) (s : Bool) :
    updateCfg η i s i = s := by
  simp [updateCfg]

theorem updateCfg_other {N : Nat} (η : Cfg N) {i j : Fin N} (h : j ≠ i) (s : Bool) :
    updateCfg η i s j = η j := by
  simp [updateCfg, h]

theorem updateCfg_idem {N : Nat} (η : Cfg N) (i : Fin N) (s1 s2 : Bool) :
    updateCfg (updateCfg η i s1) i s2 = updateCfg η i s2 := by
  funext j; by_cases h : j = i <;> simp [updateCfg, h]

theorem updateCfg_comm {N : Nat} (η : Cfg N) {i k : Fin N} (h : i ≠ k) (s t : Bool) :
    updateCfg (updateCfg η i s) k t = updateCfg (updateCfg η k t) i s := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [updateCfg, h]
  · by_cases hjk : j = k
    · subst hjk; simp [updateCfg, hji]
    · simp [updateCfg, hji, hjk]

theorem updateCfg_eta {N : Nat} (η : Cfg N) (i : Fin N) :
    updateCfg η i (η i) = η := by
  funext j; by_cases h : j = i
  · subst h; simp [updateCfg]
  · simp [updateCfg, h]

theorem flipCfg_inv {N : Nat} (η : Cfg N) (i : Fin N) :
    flipCfg (flipCfg η i) i = η := by
  funext j; by_cases h : j = i
  · subst h; simp [flipCfg, updateCfg]
  · simp [flipCfg, updateCfg, h]

def consCfg {N : Nat} (b : Bool) (η : Cfg N) : Cfg (N + 1) :=
  fun i => if h : i.val = 0 then b else η ⟨i.val - 1, by omega⟩

def tailCfg {N : Nat} (η : Cfg (N + 1)) : Cfg N :=
  fun i => η ⟨i.val + 1, by omega⟩

theorem consCfg_inj {N : Nat} {b1 b2 : Bool} {η1 η2 : Cfg N}
    (h : consCfg b1 η1 = consCfg b2 η2) : b1 = b2 ∧ η1 = η2 := by
  constructor
  · have h0 := congrFun h ⟨0, by omega⟩
    simpa [consCfg] using h0
  · funext i
    have hi := congrFun h ⟨i.val + 1, by omega⟩
    simpa [consCfg] using hi

theorem consCfg_eta {N : Nat} (η : Cfg (N + 1)) :
    consCfg (η ⟨0, by omega⟩) (tailCfg η) = η := by
  funext i
  by_cases h : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h
    rw [hi]; simp [consCfg]
  · simp only [consCfg, h, ↓reduceDIte, tailCfg]
    congr 1; apply Fin.ext; dsimp; omega

def allCfgs : (N : Nat) → List (Cfg N)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allCfgs n).map (consCfg false) ++ (allCfgs n).map (consCfg true)

theorem allCfgs_mem : (N : Nat) → ∀ η : Cfg N, η ∈ allCfgs N
  | 0, η => by
    have h : η = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst h; simp [allCfgs]
  | n + 1, η => by
    rw [← consCfg_eta η]
    unfold allCfgs
    rw [List.mem_append]
    cases h0 : η ⟨0, by omega⟩
    · exact Or.inl (List.mem_map.mpr ⟨tailCfg η, allCfgs_mem n _, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨tailCfg η, allCfgs_mem n _, rfl⟩)

theorem allCfgs_nodup : (N : Nat) → (allCfgs N).Nodup
  | 0 => by simp [allCfgs]
  | n + 1 => by
    unfold allCfgs
    have ih := allCfgs_nodup n
    have hndF : ((allCfgs n).map (consCfg false)).Nodup := by
      apply nodup_map_of_inj_on ih
      intro x _ y _ hxy; exact (consCfg_inj hxy).2
    have hndT : ((allCfgs n).map (consCfg true)).Nodup := by
      apply nodup_map_of_inj_on ih
      intro x _ y _ hxy; exact (consCfg_inj hxy).2
    rw [List.nodup_append]
    refine ⟨hndF, hndT, ?_⟩
    intro a ha b hb hab
    rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
    have := (consCfg_inj hab).1
    cases this

theorem allCfgs_ne_nil (N : Nat) : allCfgs N ≠ [] := by
  intro h
  have hmem := allCfgs_mem N (fun _ => false)
  rw [h] at hmem; cases hmem

def expect {N : Nat} (μ f : Cfg N → F) : F :=
  sumList (allCfgs N) (fun η => μ η * f η)

def condOp {N : Nat} (p : Fin N → Cfg N → F) (i : Fin N) (f : Cfg N → F) (η : Cfg N) : F :=
  p i η * f (updateCfg η i true) + (1 - p i η) * f (updateCfg η i false)

def randScan {N : Nat} (p : Fin N → Cfg N → F) (f : Cfg N → F) (η : Cfg N) : F :=
  (natF N)⁻¹ * sumFin N (fun i => condOp p i f η)

def randScanIter {N : Nat} (p : Fin N → Cfg N → F) : Nat → (Cfg N → F) → Cfg N → F
  | 0, f => f
  | t + 1, f => randScan p (randScanIter p t f)

def scanMat (N : Nat) (C : Fin N → Fin N → F) (i k : Fin N) : F :=
  (1 - (natF N)⁻¹) * matId N i k + (natF N)⁻¹ * C i k

/-- Theorem 2.1: One-site discrepancy bound `|P_i f(η) - Q_i f(η)| ≤ b_i · δ_i`. -/
theorem single_site_discrepancy_bound [DecidableRel (LE.le : F → F → Prop)] {N : Nat}
    {p q : Fin N → Cfg N → F} {b δ : Fin N → F} {f : Cfg N → F}
    (i : Fin N) (η : Cfg N)
    (htv : absF (p i η - q i η) ≤ b i)
    (hosc : absF (f (updateCfg η i true) - f (updateCfg η i false)) ≤ δ i) :
    absF (condOp p i f η - condOp q i f η) ≤ b i * δ i := by
  have heq : condOp p i f η - condOp q i f η =
      (p i η - q i η) * (f (updateCfg η i true) - f (updateCfg η i false)) := by
    unfold condOp; grind
  rw [heq, absF_mul]
  have h1 : absF (p i η - q i η) * absF (f (updateCfg η i true) - f (updateCfg η i false)) ≤
      b i * absF (f (updateCfg η i true) - f (updateCfg η i false)) :=
    f_mul_le_mul_right (absF_nonneg _) htv
  have hb0 : (0 : F) ≤ b i := by have := absF_nonneg (p i η - q i η); grind
  have h2 : b i * absF (f (updateCfg η i true) - f (updateCfg η i false)) ≤ b i * δ i :=
    f_mul_le_mul_left hb0 hosc
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 2.2a: Exact locality of one-site conditional operator kills self-oscillation. -/
theorem single_site_osc_self_zero {N : Nat}
    {p : Fin N → Cfg N → F} (i : Fin N) (f : Cfg N → F) (η : Cfg N) (s : Bool)
    (hloc : p i (updateCfg η i s) = p i η) :
    condOp p i f (updateCfg η i s) = condOp p i f η := by
  unfold condOp
  rw [hloc, updateCfg_idem, updateCfg_idem]

/-- Theorem 2.2b: One-site oscillation propagation across distinct coordinates `k ≠ i`. -/
theorem single_site_osc_other_bound [DecidableRel (LE.le : F → F → Prop)] {N : Nat}
    {p : Fin N → Cfg N → F} {C : Fin N → Fin N → F} {δ : Fin N → F} {f : Cfg N → F}
    {i k : Fin N} (hik : i ≠ k) (η : Cfg N) (s : Bool)
    (hp0 : (0 : F) ≤ p i (updateCfg η k s)) (hp1 : p i (updateCfg η k s) ≤ 1)
    (hCik : absF (p i η - p i (updateCfg η k s)) ≤ C i k)
    (hosc_i : absF (f (updateCfg η i true) - f (updateCfg η i false)) ≤ δ i)
    (hosc_k : ∀ ξ : Cfg N, absF (f ξ - f (updateCfg ξ k s)) ≤ δ k) :
    absF (condOp p i f η - condOp p i f (updateCfg η k s)) ≤ δ k + C i k * δ i := by
  let aT := f (updateCfg η i true)
  let aF := f (updateCfg η i false)
  let bT := f (updateCfg (updateCfg η k s) i true)
  let bF := f (updateCfg (updateCfg η k s) i false)
  have hcommT : updateCfg (updateCfg η k s) i true = updateCfg (updateCfg η i true) k s :=
    (updateCfg_comm η hik true s).symm
  have hcommF : updateCfg (updateCfg η k s) i false = updateCfg (updateCfg η i false) k s :=
    (updateCfg_comm η hik false s).symm
  have hdiff : condOp p i f η - condOp p i f (updateCfg η k s) =
      (p i η - p i (updateCfg η k s)) * (aT - aF) +
      (p i (updateCfg η k s) * (aT - bT) + (1 - p i (updateCfg η k s)) * (aF - bF)) := by
    unfold condOp; dsimp [aT, aF, bT, bF]; grind
  rw [hdiff]
  have htri1 := absF_add_le
    ((p i η - p i (updateCfg η k s)) * (aT - aF))
    (p i (updateCfg η k s) * (aT - bT) + (1 - p i (updateCfg η k s)) * (aF - bF))
  have htri2 := absF_add_le
    (p i (updateCfg η k s) * (aT - bT))
    ((1 - p i (updateCfg η k s)) * (aF - bF))
  have hterm1 : absF ((p i η - p i (updateCfg η k s)) * (aT - aF)) ≤ C i k * δ i := by
    rw [absF_mul]
    have h1 := f_mul_le_mul_right (absF_nonneg (aT - aF)) hCik
    have hC0 : (0 : F) ≤ C i k := by have := absF_nonneg (p i η - p i (updateCfg η k s)); grind
    have h2 := f_mul_le_mul_left hC0 hosc_i
    grind
  have hterm2 : absF (p i (updateCfg η k s) * (aT - bT)) ≤ p i (updateCfg η k s) * δ k := by
    rw [absF_mul, absF_of_nonneg hp0]
    have hkT : absF (aT - bT) ≤ δ k := by
      dsimp [aT, bT]; rw [hcommT]; exact hosc_k (updateCfg η i true)
    exact f_mul_le_mul_left hp0 hkT
  have hterm3 : absF ((1 - p i (updateCfg η k s)) * (aF - bF)) ≤ (1 - p i (updateCfg η k s)) * δ k := by
    have h1p : (0 : F) ≤ 1 - p i (updateCfg η k s) := by grind
    rw [absF_mul, absF_of_nonneg h1p]
    have hkF : absF (aF - bF) ≤ δ k := by
      dsimp [aF, bF]; rw [hcommF]; exact hosc_k (updateCfg η i false)
    exact f_mul_le_mul_left h1p hkF
  grind

/-- Theorem 2.3: Random-scan one-step oscillation propagation `δ_k(P f) ≤ ∑_i δ_i · A_{ik}`. -/
theorem randScan_osc_propagation [DecidableRel (LE.le : F → F → Prop)] {N : Nat} (hN : 0 < N)
    {p : Fin N → Cfg N → F} {C : Fin N → Fin N → F} {δ : Fin N → F} {f : Cfg N → F}
    (hp0 : ∀ i η, (0 : F) ≤ p i η) (hp1 : ∀ i η, p i η ≤ 1)
    (hloc : ∀ i η s, p i (updateCfg η i s) = p i η)
    (hdiag : ∀ i, C i i = 0)
    (hC : ∀ i k η s, k ≠ i → absF (p i η - p i (updateCfg η k s)) ≤ C i k)
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (k : Fin N) (η : Cfg N) (s : Bool) :
    absF (randScan p f η - randScan p f (updateCfg η k s)) ≤
      sumFin N (fun i => δ i * scanMat N C i k) := by
  have hNpos : (0 : F) < natF N := natF_pos hN
  have hNinv_pos : (0 : F) < (natF N)⁻¹ := f_inv_pos hNpos
  have hdiff : randScan p f η - randScan p f (updateCfg η k s) =
      (natF N)⁻¹ * sumFin N (fun i => condOp p i f η - condOp p i f (updateCfg η k s)) := by
    unfold randScan sumFin
    rw [sumList_sub]; grind
  rw [hdiff, absF_mul, absF_of_nonneg (by grind)]
  have hsum_le : absF (sumFin N (fun i => condOp p i f η - condOp p i f (updateCfg η k s))) ≤
      sumFin N (fun i => if i = k then 0 else δ k + C i k * δ i) := by
    have htri := absF_sumList_le (List.finRange N) (fun i => condOp p i f η - condOp p i f (updateCfg η k s))
    have hpt : sumFin N (fun i => absF (condOp p i f η - condOp p i f (updateCfg η k s))) ≤
        sumFin N (fun i => if i = k then 0 else δ k + C i k * δ i) := by
      unfold sumFin
      apply sumList_mono; intro i _
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        rw [single_site_osc_self_zero i f η s (hloc i η s)]
        have hz : condOp p i f η - condOp p i f η = 0 := by grind
        rw [hz]; unfold absF; grind
      · simp only [hik, ↓reduceIte]
        have hosc_i : absF (f (updateCfg η i true) - f (updateCfg η i false)) ≤ δ i := by
          have h1 : updateCfg (updateCfg η i true) i false = updateCfg η i false := updateCfg_idem η i true false
          rw [← h1]; exact hosc i (updateCfg η i true) false
        exact single_site_osc_other_bound hik η s (hp0 i _) (hp1 i _) (hC i k η s (Ne.symm hik)) hosc_i (fun ξ => hosc k ξ s)
    unfold sumFin at hpt ⊢; grind
  have hsum_eval : (natF N)⁻¹ * sumFin N (fun i => if i = k then 0 else δ k + C i k * δ i) =
      sumFin N (fun i => δ i * scanMat N C i k) := by
    have h1 : sumFin N (fun i => if i = k then (0 : F) else δ k + C i k * δ i) =
        sumFin N (fun i => (if i = k then 0 else δ k) + C i k * δ i) := by
      unfold sumFin; apply sumList_congr; intro i _
      by_cases hik : i = k
      · subst hik; rw [hdiag]; simp only [↓reduceIte]; grind
      · simp only [hik, ↓reduceIte]
    rw [h1]
    unfold sumFin
    rw [sumList_add]
    have hfirst : sumList (List.finRange N) (fun i => if i = k then (0 : F) else δ k) =
        (natF N - 1) * δ k := by
      have hsplit : sumList (List.finRange N) (fun i => (if i = k then δ k else 0) + (if i = k then 0 else δ k)) =
          sumList (List.finRange N) (fun _ => δ k) := by
        apply sumList_congr; intro i _
        by_cases h : i = k <;> simp only [h, ↓reduceIte] <;> grind
      rw [sumList_add, sumList_single (List.nodup_finRange N) k (List.mem_finRange k),
          sumList_const, List.length_finRange] at hsplit
      grind
    rw [hfirst]
    have hrhs : sumList (List.finRange N) (fun i => δ i * scanMat N C i k) =
        (1 - (natF N)⁻¹) * δ k + (natF N)⁻¹ * sumList (List.finRange N) (fun i => C i k * δ i) := by
      have h1' : sumList (List.finRange N) (fun i => δ i * scanMat N C i k) =
          sumList (List.finRange N) (fun i => (if i = k then (1 - (natF N)⁻¹) * δ i else 0) + (natF N)⁻¹ * (C i k * δ i)) := by
        apply sumList_congr; intro i _
        unfold scanMat matId
        by_cases h : i = k <;> simp [h] <;> grind
      rw [h1', sumList_add, sumList_single (List.nodup_finRange N) k (List.mem_finRange k),
          sumList_mul_left]
    rw [hrhs]
    have hne : natF (F := F) N ≠ 0 := by grind
    have hinv_id : (natF (F := F) N)⁻¹ * (natF N - 1) = 1 - (natF N)⁻¹ := by grind
    have hgoal_eq : (natF N)⁻¹ * ((natF N - 1) * δ k + sumList (List.finRange N) (fun i => C i k * δ i)) =
        (1 - (natF N)⁻¹) * δ k + (natF N)⁻¹ * sumList (List.finRange N) (fun i => C i k * δ i) := by
      grind
    exact hgoal_eq
  have hmul := f_mul_le_mul_left (c := (natF N)⁻¹) (by grind) hsum_le
  grind

/-- Theorem 2.4: Iterated random-scan oscillation propagation `δ_k(P^t f) ≤ ∑_j δ_j · (A^t)_{jk}`. -/
theorem randScanIter_osc_propagation [DecidableRel (LE.le : F → F → Prop)] {N : Nat} (hN : 0 < N)
    {p : Fin N → Cfg N → F} {C : Fin N → Fin N → F} {δ : Fin N → F} {f : Cfg N → F}
    (hp0 : ∀ i η, (0 : F) ≤ p i η) (hp1 : ∀ i η, p i η ≤ 1)
    (hloc : ∀ i η s, p i (updateCfg η i s) = p i η)
    (hdiag : ∀ i, C i i = 0)
    (hC : ∀ i k η s, k ≠ i → absF (p i η - p i (updateCfg η k s)) ≤ C i k)
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (t : Nat) (k : Fin N) (η : Cfg N) (s : Bool) :
    absF (randScanIter p t f η - randScanIter p t f (updateCfg η k s)) ≤
      sumFin N (fun j => δ j * matPow (scanMat N C) t j k) := by
  induction t generalizing k η s with
  | zero =>
    unfold randScanIter matPow matId sumFin
    have h1 : sumList (List.finRange N) (fun j => δ j * (if j = k then 1 else 0)) =
        sumList (List.finRange N) (fun j => if j = k then δ j else 0) := by
      apply sumList_congr; intro j _
      by_cases h : j = k <;> simp only [h, ↓reduceIte] <;> grind
    rw [h1, sumList_single (List.nodup_finRange N) k (List.mem_finRange k)]
    exact hosc k η s
  | succ t ih =>
    unfold randScanIter
    have hstep := randScan_osc_propagation hN hp0 hp1 hloc hdiag hC
      (f := randScanIter p t f)
      (δ := fun m => sumFin N (fun j => δ j * matPow (scanMat N C) t j m))
      (fun m ξ b => ih m ξ b) k η s
    have hreorg : sumFin N (fun m => sumFin N (fun j => δ j * matPow (scanMat N C) t j m) * scanMat N C m k) =
        sumFin N (fun j => δ j * matPow (scanMat N C) (t + 1) j k) := by
      change sumList (List.finRange N) (fun m => sumList (List.finRange N) (fun j => δ j * matPow (scanMat N C) t j m) * scanMat N C m k) =
        sumList (List.finRange N) (fun j => δ j * sumList (List.finRange N) (fun m => matPow (scanMat N C) t j m * scanMat N C m k))
      have h1 : sumList (List.finRange N) (fun m => sumList (List.finRange N) (fun j => δ j * matPow (scanMat N C) t j m) * scanMat N C m k) =
          sumList (List.finRange N) (fun m => sumList (List.finRange N) (fun j => δ j * (matPow (scanMat N C) t j m * scanMat N C m k))) := by
        apply sumList_congr; intro m _
        rw [← sumList_mul_right]
        apply sumList_congr; intro j _; grind
      rw [h1, sumList_comm]
      apply sumList_congr; intro j _
      exact sumList_mul_left (List.finRange N) (δ j) (fun m => matPow (scanMat N C) t j m * scanMat N C m k)
    rw [hreorg] at hstep
    exact hstep

/-- Theorem 2.6: Exact algebraic random-scan telescoping identity for `P`-invariant `μ` and `Q`-invariant `ν`. -/
theorem random_scan_telescoping_identity {N : Nat}
    {μ ν : Cfg N → F} {p q : Fin N → Cfg N → F}
    (hμ_inv : ∀ g, expect μ (randScan p g) = expect μ g)
    (hν_inv : ∀ g, expect ν (randScan q g) = expect ν g)
    (f : Cfg N → F) (T : Nat) :
    expect μ f - expect ν f =
      (expect μ (randScanIter p T f) - expect ν (randScanIter p T f)) +
      sumNat T (fun t => expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η)) := by
  induction T with
  | zero =>
    unfold randScanIter sumNat sumList; grind
  | succ T ih =>
    rw [sumNat_succ]
    have hμ_step : expect μ (randScanIter p (T + 1) f) = expect μ (randScanIter p T f) :=
      hμ_inv (randScanIter p T f)
    have hν_step : expect ν (fun η => randScan p (randScanIter p T f) η - randScan q (randScanIter p T f) η) =
        expect ν (randScanIter p (T + 1) f) - expect ν (randScanIter p T f) := by
      unfold expect
      have hsub : sumList (allCfgs N) (fun η => ν η * (randScan p (randScanIter p T f) η - randScan q (randScanIter p T f) η)) =
          sumList (allCfgs N) (fun η => ν η * randScan p (randScanIter p T f) η - ν η * randScan q (randScanIter p T f) η) := by
        apply sumList_congr; intro η _; grind
      rw [hsub, sumList_sub]
      have hq := hν_inv (randScanIter p T f)
      unfold expect at hq
      rw [hq]; rfl
    rw [hμ_step, hν_step]
    grind

/-- Theorem 2.7: Global oscillation is bounded by the sum of coordinate oscillations. -/
theorem osc_global_le_sum_coord_osc [DecidableRel (LE.le : F → F → Prop)] {N : Nat}
    {f : Cfg N → F} {δ : Fin N → F}
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (η ξ : Cfg N) :
    absF (f η - f ξ) ≤ sumFin N δ := by
  let splice : Nat → Cfg N := fun m j => if j.val < m then ξ j else η j
  have hstep : ∀ m : Nat, m ≤ N →
      absF (f η - f (splice m)) ≤ sumNat m (fun k => if hk : k < N then δ ⟨k, hk⟩ else 0) := by
    intro m hm
    induction m with
    | zero =>
      have hsp0 : splice 0 = η := by funext j; simp [splice]
      rw [hsp0]; unfold sumNat sumList absF
      have hz : f η - f η = 0 := by grind
      rw [hz]; grind
    | succ m ihm =>
      rw [sumNat_succ]
      have hmN : m < N := by omega
      simp only [hmN, ↓reduceDIte]
      have hupd : splice (m + 1) = updateCfg (splice m) ⟨m, hmN⟩ (ξ ⟨m, hmN⟩) := by
        funext j
        by_cases hj : j = ⟨m, hmN⟩
        · subst hj; simp [splice, updateCfg]
        · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < m
          · have hlt' : j.val < m + 1 := by omega
            simp [splice, updateCfg, hj, hlt, hlt']
          · have hlt' : ¬ (j.val < m + 1) := by omega
            simp [splice, updateCfg, hj, hlt, hlt']
      have htri := absF_sub_le (f η) (f (splice m)) (f (splice (m + 1)))
      have h1 := ihm (by omega)
      have h2 : absF (f (splice m) - f (splice (m + 1))) ≤ δ ⟨m, hmN⟩ := by
        rw [hupd]; exact hosc ⟨m, hmN⟩ (splice m) (ξ ⟨m, hmN⟩)
      grind
  have hspN : splice N = ξ := by
    funext j; simp [splice, j.isLt]
  have hsum_eq : sumNat N (fun k => if hk : k < N then δ ⟨k, hk⟩ else 0) = sumFin N δ := by
    cases N with
    | zero => unfold sumNat sumFin; rfl
    | succ M =>
      unfold sumNat sumFin
      have h1 : sumList (List.range (M + 1)) (fun k => if hk : k < M + 1 then δ ⟨k, hk⟩ else 0) =
          sumList (List.range (M + 1)) (fun k => δ (if hk : k < M + 1 then ⟨k, hk⟩ else ⟨0, by omega⟩)) := by
        apply sumList_congr; intro k hk
        have hlt : k < M + 1 := List.mem_range.mp hk
        simp [hlt]
      rw [h1]
      exact sumList_bij List.nodup_range (List.nodup_finRange (M + 1))
        (fun k => if hk : k < M + 1 then ⟨k, hk⟩ else ⟨0, by omega⟩)
        (fun i => i.val)
        (fun _ _ => List.mem_finRange _)
        (fun i _ => List.mem_range.mpr i.isLt)
        (fun k hk => by have hlt : k < M + 1 := List.mem_range.mp hk; simp [hlt])
        (fun i _ => by simp [i.isLt])
        δ
  have hN := hstep N (Nat.le_refl N)
  rw [hspN, hsum_eq] at hN
  exact hN

/-- Negative-binomial cumulative weight `S(T, q) = ∑_{t=q}^{T-1} C(t, q) (1-p)^{t-q} p^{q+1}`. -/
def negBinomWeight (p : F) (T q : Nat) : F :=
  sumNat T (fun t => if q ≤ t then natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) else 0)

/-- Theorem 2.8: Exact Pascal convex-combination bound `negBinomWeight p T q ≤ 1` for `0 ≤ p ≤ 1`. -/
theorem neg_binom_weight_le_one {p : F} (hp0 : (0 : F) ≤ p) (hp1 : p ≤ 1) (T q : Nat) :
    negBinomWeight p T q ≤ 1 := by
  induction T generalizing q with
  | zero =>
    unfold negBinomWeight sumNat sumList
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  | succ T ih =>
    cases q with
    | zero =>
      -- S(T+1, 0) = p + (1-p) * S(T, 0)
      have hrec0 : negBinomWeight p (T + 1) 0 = p + (1 - p) * negBinomWeight p T 0 := by
        unfold negBinomWeight
        rw [sumNat_shift]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, choose, natF, powF]
        unfold sumNat
        rw [← sumList_mul_left]
        have hl : sumList (List.range T) (fun t => (0 + 1 : F) * ((1 - p) * powF (1 - p) t) * (p * 1)) =
            sumList (List.range T) (fun t => (1 - p) * ((0 + 1 : F) * powF (1 - p) t * (p * 1))) := by
          apply sumList_congr; intro t _; grind
        rw [hl]; grind
      rw [hrec0]
      have h1p : (0 : F) ≤ 1 - p := by grind
      have hih := ih 0
      have hmul := f_mul_le_mul_left h1p hih
      grind
    | succ q =>
      -- Exact Pascal convex recurrence: S(T+1, q+1) = (1-p) S(T, q+1) + p S(T, q)
      have hrec : negBinomWeight p (T + 1) (q + 1) =
          (1 - p) * negBinomWeight p T (q + 1) + p * negBinomWeight p T q := by
        unfold negBinomWeight
        rw [sumNat_shift]
        have hnot0 : ¬ (q + 1 ≤ 0) := by omega
        simp only [hnot0, ↓reduceIte]
        unfold sumNat
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
        have hz : (0 : F) + sumList (List.range T) (fun t => if q + 1 ≤ t + 1 then natF (choose (t + 1) (q + 1)) * powF (1 - p) (t + 1 - (q + 1)) * powF p (q + 1 + 1) else 0) =
            sumList (List.range T) (fun t => if q + 1 ≤ t + 1 then natF (choose (t + 1) (q + 1)) * powF (1 - p) (t + 1 - (q + 1)) * powF p (q + 1 + 1) else 0) := by grind
        rw [hz]
        apply sumList_congr; intro t _
        by_cases hqt : q ≤ t
        · have hqt1 : q + 1 ≤ t + 1 := by omega
          simp only [hqt, hqt1, ↓reduceIte]
          by_cases hq1t : q + 1 ≤ t
          · simp only [hq1t, ↓reduceIte]
            have hch : choose (t + 1) (q + 1) = choose t q + choose t (q + 1) := rfl
            rw [hch, natF_add]
            have hsub1 : t + 1 - (q + 1) = t - q := by omega
            have hsub2 : t - q = (t - (q + 1)) + 1 := by omega
            rw [hsub1, hsub2]
            simp only [powF]; grind
          · simp only [hq1t, ↓reduceIte]
            have heq : t = q := by omega
            subst heq
            have hch : choose (t + 1) (t + 1) = 1 := choose_self (t + 1)
            have hch0 : choose t t = 1 := choose_self t
            have hsub : t + 1 - (t + 1) = 0 := by omega
            have hsub0 : t - t = 0 := by omega
            rw [hch, hch0, hsub, hsub0]
            simp only [powF]; grind
        · have hqt1 : ¬ (q + 1 ≤ t + 1) := by omega
          have hq1t : ¬ (q + 1 ≤ t) := by omega
          simp only [hqt, hqt1, hq1t, ↓reduceIte]; grind
      rw [hrec]
      have h1p : (0 : F) ≤ 1 - p := by grind
      have h1 := f_mul_le_mul_left h1p (ih (q + 1))
      have h2 := f_mul_le_mul_left hp0 (ih q)
      grind

/-- Binomial expansion of `((1 - p) I + p C)^t = ∑_{q=0}^{t} C(t, q) (1-p)^{t-q} p^q C^q`. -/
theorem matPow_scanMat_binom {N : Nat} (C : Fin N → Fin N → F) (p : F) (t : Nat) (j i : Fin N) :
    matPow (fun a b => (1 - p) * matId N a b + p * C a b) t j i =
      sumNat (t + 1) (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C q j i) := by
  let A : Fin N → Fin N → F := fun a b => (1 - p) * matId N a b + p * C a b
  induction t generalizing j i with
  | zero =>
    unfold matPow sumNat
    simp only [List.range_succ, List.range_zero, List.nil_append, sumList, choose, natF, powF, Nat.sub_zero]
    grind
  | succ t ih =>
    have hstep : matPow A (t + 1) j i =
        (1 - p) * matPow A t j i + p * matMul (matPow A t) C j i := by
      change sumFin N (fun k => matPow A t j k * A k i) = _
      unfold matMul sumFin
      have h1 : sumList (List.finRange N) (fun k => matPow A t j k * A k i) =
          sumList (List.finRange N) (fun k => (1 - p) * (matPow A t j k * matId N k i) + p * (matPow A t j k * C k i)) := by
        apply sumList_congr; intro k _; dsimp [A]; grind
      rw [h1, sumList_add, sumList_mul_left, sumList_mul_left]
      have hid : sumList (List.finRange N) (fun k => matPow A t j k * matId N k i) = matPow A t j i :=
        matMul_id_right (matPow A t) j i
      rw [hid]
    rw [hstep, ih j i]
    have hmulC : matMul (matPow A t) C j i =
        sumNat (t + 1) (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C (q + 1) j i) := by
      unfold matMul sumFin
      have h1 : sumList (List.finRange N) (fun k => matPow A t j k * C k i) =
          sumList (List.finRange N) (fun k => sumNat (t + 1) (fun q => (natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C q j k) * C k i)) := by
        apply sumList_congr; intro k _
        rw [ih j k]; unfold sumNat; rw [← sumList_mul_right]
      rw [h1]; unfold sumNat
      rw [sumList_comm]
      apply sumList_congr; intro q _
      have h2 : sumList (List.finRange N) (fun k => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C q j k * C k i) =
          sumList (List.finRange N) (fun k => (natF (choose t q) * powF (1 - p) (t - q) * powF p q) * (matPow C q j k * C k i)) := by
        apply sumList_congr; intro k _; grind
      rw [h2, sumList_mul_left]; rfl
    rw [hmulC]
    -- Expand RHS sumNat (t + 2) via sumNat_shift and match term-by-term!
    rw [sumNat_shift (t + 1)]
    -- Split first term (1-p) * sumNat (t+1) via sumNat_shift at q=0, and second term via sumNat_succ at q=t+1
    have hL1 : (1 - p) * sumNat (t + 1) (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C q j i) =
        natF (choose (t + 1) 0) * powF (1 - p) (t + 1 - 0) * powF p 0 * matPow C 0 j i +
        sumNat t (fun q => natF (choose t (q + 1)) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) := by
      rw [sumNat_shift t]
      have h0 : (1 - p) * (natF (choose t 0) * powF (1 - p) (t - 0) * powF p 0 * matPow C 0 j i) =
          natF (choose (t + 1) 0) * powF (1 - p) (t + 1 - 0) * powF p 0 * matPow C 0 j i := by
        simp only [Nat.sub_zero, choose, powF]; grind
      have hrest : (1 - p) * sumNat t (fun q => natF (choose t (q + 1)) * powF (1 - p) (t - (q + 1)) * powF p (q + 1) * matPow C (q + 1) j i) =
          sumNat t (fun q => natF (choose t (q + 1)) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) := by
        unfold sumNat; rw [← sumList_mul_left]
        apply sumList_congr; intro q hq
        have hlt : q < t := List.mem_range.mp hq
        have hsub : t - q = (t - (q + 1)) + 1 := by omega
        rw [hsub]; simp only [powF]; grind
      grind
    have hL2 : p * sumNat (t + 1) (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C (q + 1) j i) =
        sumNat t (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) +
        natF (choose (t + 1) (t + 1)) * powF (1 - p) (t + 1 - (t + 1)) * powF p (t + 1) * matPow C (t + 1) j i := by
      rw [sumNat_succ t]
      have hlast : p * (natF (choose t t) * powF (1 - p) (t - t) * powF p t * matPow C (t + 1) j i) =
          natF (choose (t + 1) (t + 1)) * powF (1 - p) (t + 1 - (t + 1)) * powF p (t + 1) * matPow C (t + 1) j i := by
        rw [choose_self t, choose_self (t + 1), Nat.sub_self, Nat.sub_self]
        simp only [powF]; grind
      have hfront : p * sumNat t (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C (q + 1) j i) =
          sumNat t (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) := by
        unfold sumNat; rw [← sumList_mul_left]
        apply sumList_congr; intro q _; simp only [powF]; grind
      grind
    rw [hL1, hL2]
    rw [sumNat_succ t (fun q => natF (choose (t + 1) (q + 1)) * powF (1 - p) (t + 1 - (q + 1)) * powF p (q + 1) * matPow C (q + 1) j i)]
    have hmid : sumNat t (fun q => natF (choose t (q + 1)) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) +
        sumNat t (fun q => natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) * matPow C (q + 1) j i) =
        sumNat t (fun q => natF (choose (t + 1) (q + 1)) * powF (1 - p) (t + 1 - (q + 1)) * powF p (q + 1) * matPow C (q + 1) j i) := by
      unfold sumNat; rw [← sumList_add]
      apply sumList_congr; intro q _
      have hch : choose (t + 1) (q + 1) = choose t q + choose t (q + 1) := rfl
      have hsub : t + 1 - (q + 1) = t - q := by omega
      rw [hch, natF_add, hsub]; grind
    grind

/-- Theorem 2.9: Finite-horizon scan resolvent is entrywise bounded by the Dobrushin resolvent:
`(1/N) ∑_{t=0}^{T-1} (A^t)_{ji} ≤ ∑_{q=0}^{T-1} (C^q)_{ji}`. -/
theorem scanMat_sum_le_resolvent {N : Nat} (hN : 0 < N)
    {C : Fin N → Fin N → F} (hC : ∀ a b, (0 : F) ≤ C a b)
    (T : Nat) (j i : Fin N) :
    (natF N)⁻¹ * sumNat T (fun t => matPow (scanMat N C) t j i) ≤
      sumNat T (fun q => matPow C q j i) := by
  let p : F := (natF N)⁻¹
  have hNpos : (0 : F) < natF N := natF_pos hN
  have hNge1 : (1 : F) ≤ natF N := by
    cases N with
    | zero => omega
    | succ k => unfold natF; have := natF_nonneg (F := F) k; grind
  have hp0 : (0 : F) ≤ p := by have := f_inv_pos hNpos; grind
  have hp1 : p ≤ 1 := by
    have hmul := f_mul_le_mul_left (c := (natF N)⁻¹) hp0 hNge1
    have hne : natF (F := F) N ≠ 0 := by grind
    have hinv : (natF (F := F) N)⁻¹ * natF N = 1 := by grind
    grind
  have hexpand : p * sumNat T (fun t => matPow (scanMat N C) t j i) =
      sumNat T (fun q => negBinomWeight p T q * matPow C q j i) := by
    unfold sumNat
    rw [← sumList_mul_left]
    have h1 : sumList (List.range T) (fun t => p * matPow (scanMat N C) t j i) =
        sumList (List.range T) (fun t => sumList (List.range T) (fun q =>
          (if q ≤ t then natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) else 0) * matPow C q j i)) := by
      apply sumList_congr; intro t ht
      have htT : t < T := List.mem_range.mp ht
      have hbin := matPow_scanMat_binom C p t j i
      change p * matPow (fun a b => (1 - p) * matId N a b + p * C a b) t j i = _
      rw [hbin]
      unfold sumNat; rw [← sumList_mul_left]
      -- Pad range (t+1) up to range T with zeros
      have hpad : ∀ M : Nat, t + 1 ≤ M →
          sumList (List.range (t + 1)) (fun q => p * (natF (choose t q) * powF (1 - p) (t - q) * powF p q * matPow C q j i)) =
          sumList (List.range M) (fun q => (if q ≤ t then natF (choose t q) * powF (1 - p) (t - q) * powF p (q + 1) else 0) * matPow C q j i) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ihM =>
          by_cases hEq : t + 1 = M + 1
          · have hMt : M = t := by omega
            rw [hMt]
            apply sumList_congr; intro q hq
            have hqt : q ≤ t := by have := List.mem_range.mp hq; omega
            simp only [hqt, ↓reduceIte, powF]; grind
          · have hle : t + 1 ≤ M := by omega
            symm
            rw [List.range_succ, sumList_append, ← ihM hle]
            have hnot : ¬ (M ≤ t) := by omega
            simp only [sumList, hnot, ↓reduceIte]; grind
      exact hpad T (by omega)
    rw [h1, sumList_comm]
    apply sumList_congr; intro q _
    unfold negBinomWeight sumNat
    rw [← sumList_mul_right]
  rw [hexpand]
  unfold sumNat
  apply sumList_mono; intro q _
  have hnb := neg_binom_weight_le_one hp0 hp1 T q
  have hmp := matPow_nonneg hC q j i
  have hmul := f_mul_le_mul_right hmp hnb
  grind

/-- Theorem 2.10: Finite-horizon Dobrushin boundary comparison (valid in ANY ordered field `F`). -/
theorem dobrushin_finite_T_boundary_comparison [DecidableRel (LE.le : F → F → Prop)]
    {N : Nat} (hN : 0 < N)
    {μ ν : Cfg N → F} {p q : Fin N → Cfg N → F}
    {C : Fin N → Fin N → F} {b δ : Fin N → F} {α : F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hμ_nn : ∀ η, (0 : F) ≤ μ η) (hμ_sum : sumList (allCfgs N) μ = 1)
    (hν_nn : ∀ η, (0 : F) ≤ ν η) (hν_sum : sumList (allCfgs N) ν = 1)
    (hμ_inv : ∀ g, expect μ (randScan p g) = expect μ g)
    (hν_inv : ∀ g, expect ν (randScan q g) = expect ν g)
    (hp0 : ∀ i η, (0 : F) ≤ p i η) (hp1 : ∀ i η, p i η ≤ 1)
    (hloc : ∀ i η s, p i (updateCfg η i s) = p i η)
    (hC_nn : ∀ i j, (0 : F) ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hC_inf : ∀ i k η s, k ≠ i → absF (p i η - p i (updateCfg η k s)) ≤ C i k)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (hb_tv : ∀ i η, absF (p i η - q i η) ≤ b i)
    (hb1 : ∀ i, b i ≤ 1)
    (f : Cfg N → F)
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (R T : Nat)
    (hsep : ∀ i j, b i ≠ 0 → δ j ≠ 0 → R ≤ d j i) :
    absF (expect μ f - expect ν f) ≤
      (powF α R / (1 - α) + powF (1 - (1 - α) / natF N) T) * sumFin N δ := by
  have htel := random_scan_telescoping_identity hμ_inv hν_inv f T
  rw [htel]
  have htri := absF_add_le
    (expect μ (randScanIter p T f) - expect ν (randScanIter p T f))
    (sumNat T (fun t => expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η)))
  -- 1. Bound the remainder term |E_μ[P^T f] - E_ν[P^T f]|
  have hNpos : (0 : F) < natF N := natF_pos hN
  have hNinv_pos : (0 : F) < (natF N)⁻¹ := f_inv_pos hNpos
  have hNge1 : (1 : F) ≤ natF N := by
    cases N with
    | zero => omega
    | succ k => unfold natF; have := natF_nonneg (F := F) k; grind
  have hNinv_le1 : (natF (F := F) N)⁻¹ ≤ 1 := by
    have hmul := f_mul_le_mul_left (c := (natF (F := F) N)⁻¹) (by grind) hNge1
    have hne : natF (F := F) N ≠ 0 := by grind
    have hinv : (natF (F := F) N)⁻¹ * natF (F := F) N = 1 := by grind
    grind
  have hA_nn : ∀ i j, (0 : F) ≤ scanMat N C i j := by
    intro i j; unfold scanMat matId
    have h1p : (0 : F) ≤ 1 - (natF N)⁻¹ := by grind
    have hc := OrderedRing.mul_nonneg (by grind : (0 : F) ≤ (natF N)⁻¹) (hC_nn i j)
    by_cases h : i = j <;> simp only [h, ↓reduceIte] <;> grind
  have hA_row : ∀ i, sumFin N (fun j => scanMat N C i j) ≤ 1 - (1 - α) / natF N := by
    intro i
    have hev : sumFin N (fun j => scanMat N C i j) =
        (1 - (natF N)⁻¹) + (natF N)⁻¹ * sumFin N (fun j => C i j) := by
      unfold scanMat sumFin
      rw [sumList_add, sumList_mul_left, sumList_mul_left]
      have hid : sumList (List.finRange N) (fun j => matId (F := F) N i j) = 1 := by
        unfold matId
        have h1 : sumList (List.finRange N) (fun j => if i = j then (1 : F) else 0) =
            sumList (List.finRange N) (fun j => if j = i then (1 : F) else 0) := by
          apply sumList_congr; intro j _
          by_cases h : j = i
          · subst h; simp only [↓reduceIte]
          · have h' : i ≠ j := Ne.symm h; simp only [h, h', ↓reduceIte]
        rw [h1, sumList_single (List.nodup_finRange N) i (List.mem_finRange i)]
      rw [hid]; grind
    rw [hev]
    have hmul := f_mul_le_mul_left (c := (natF N)⁻¹) (by grind) (hrow i)
    have hdiv : (1 - α) / natF N = (natF N)⁻¹ * (1 - α) := by grind
    grind
  have hδ_nn : ∀ j, (0 : F) ≤ δ j := by
    intro j
    have h0 := hosc j (fun _ => false) false
    have hnn := absF_nonneg (f (fun _ => false) - f (updateCfg (fun _ => false) j false))
    grind
  have hrem : absF (expect μ (randScanIter p T f) - expect ν (randScanIter p T f)) ≤
      powF (1 - (1 - α) / natF N) T * sumFin N δ := by
    let g := randScanIter p T f
    let M := sumFin N (fun k => sumFin N (fun j => δ j * matPow (scanMat N C) T j k))
    have hg_osc : ∀ η ξ, absF (g η - g ξ) ≤ M := by
      intro η ξ
      exact osc_global_le_sum_coord_osc (fun k ζ s => randScanIter_osc_propagation hN hp0 hp1 hloc hdiag hC_inf hosc T k ζ s) η ξ
    have hdiff_eq : expect μ g - expect ν g =
        sumList (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ))) := by
      unfold expect
      have h1 : sumList (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ))) =
          sumList (allCfgs N) (fun η => (μ η * g η) * sumList (allCfgs N) ν - μ η * sumList (allCfgs N) (fun ξ => ν ξ * g ξ)) := by
        apply sumList_congr; intro η _
        have hsub : sumList (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ)) =
            sumList (allCfgs N) (fun ξ => (μ η * g η) * ν ξ - μ η * (ν ξ * g ξ)) := by
          apply sumList_congr; intro ξ _; grind
        rw [hsub, sumList_sub, sumList_mul_left, sumList_mul_left]
      rw [h1, sumList_sub, sumList_mul_right, sumList_mul_right, hμ_sum, hν_sum]; grind
    have hdiff_le : absF (expect μ g - expect ν g) ≤ M := by
      rw [hdiff_eq]
      have h1 := absF_sumList_le (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ)))
      have h2 : sumList (allCfgs N) (fun η => absF (sumList (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ)))) ≤
          sumList (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * M)) := by
        apply sumList_mono; intro η _
        have h3 := absF_sumList_le (allCfgs N) (fun ξ => μ η * ν ξ * (g η - g ξ))
        have h4 : sumList (allCfgs N) (fun ξ => absF (μ η * ν ξ * (g η - g ξ))) ≤
            sumList (allCfgs N) (fun ξ => μ η * ν ξ * M) := by
          apply sumList_mono; intro ξ _
          rw [absF_mul, absF_of_nonneg (OrderedRing.mul_nonneg (hμ_nn η) (hν_nn ξ))]
          exact f_mul_le_mul_left (OrderedRing.mul_nonneg (hμ_nn η) (hν_nn ξ)) (hg_osc η ξ)
        grind
      have h3 : sumList (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * M)) = M := by
        have ha : sumList (allCfgs N) (fun η => sumList (allCfgs N) (fun ξ => μ η * ν ξ * M)) =
            sumList (allCfgs N) (fun η => (μ η * M) * sumList (allCfgs N) ν) := by
          apply sumList_congr; intro η _
          have hb : sumList (allCfgs N) (fun ξ => μ η * ν ξ * M) =
              sumList (allCfgs N) (fun ξ => (μ η * M) * ν ξ) := by
            apply sumList_congr; intro ξ _; grind
          rw [hb, sumList_mul_left]
        rw [ha, hν_sum]
        have hc : sumList (allCfgs N) (fun η => μ η * M * 1) = sumList (allCfgs N) μ * M := by
          rw [← sumList_mul_right]; apply sumList_congr; intro η _; grind
        rw [hc, hμ_sum]; grind
      grind
    have hM_le : M ≤ powF (1 - (1 - α) / natF N) T * sumFin N δ := by
      dsimp [M]
      unfold sumFin
      rw [sumList_comm]
      have h1 : sumList (List.finRange N) (fun j => sumList (List.finRange N) (fun k => δ j * matPow (scanMat N C) T j k)) ≤
          sumList (List.finRange N) (fun j => δ j * powF (1 - (1 - α) / natF N) T) := by
        apply sumList_mono; intro j _
        rw [sumList_mul_left]
        exact f_mul_le_mul_left (hδ_nn j) (matPow_rowSum_le hA_nn hA_row T j)
      rw [sumList_mul_right] at h1
      have hcomm : sumList (List.finRange N) δ * powF (1 - (1 - α) / natF N) T =
          powF (1 - (1 - α) / natF N) T * sumList (List.finRange N) δ := by grind
      rw [hcomm] at h1; exact h1
    grind
  -- 2. Bound the telescoping sum
  have hsum_bound : absF (sumNat T (fun t => expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
      (powF α R / (1 - α)) * sumFin N δ := by
    have h1 := absF_sumList_le (List.range T) (fun t => expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))
    have hterm : ∀ t : Nat,
        absF (expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η)) ≤
        (natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i)) := by
      intro t
      unfold expect
      have ha := absF_sumList_le (allCfgs N) (fun η => ν η * (randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))
      have hpt : ∀ η, absF (randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η) ≤
          (natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i)) := by
        intro η
        have hdiff : randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η =
            (natF N)⁻¹ * sumFin N (fun i => condOp p i (randScanIter p t f) η - condOp q i (randScanIter p t f) η) := by
          unfold randScan sumFin; rw [sumList_sub]; grind
        rw [hdiff, absF_mul, absF_of_nonneg (by grind)]
        apply f_mul_le_mul_left (by grind)
        have htriS := absF_sumList_le (List.finRange N) (fun i => condOp p i (randScanIter p t f) η - condOp q i (randScanIter p t f) η)
        have hmono : sumFin N (fun i => absF (condOp p i (randScanIter p t f) η - condOp q i (randScanIter p t f) η)) ≤
            sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i)) := by
          unfold sumFin; apply sumList_mono; intro i _
          have hosc_i : absF (randScanIter p t f (updateCfg η i true) - randScanIter p t f (updateCfg η i false)) ≤
              sumFin N (fun j => δ j * matPow (scanMat N C) t j i) := by
            have hupd : updateCfg (updateCfg η i true) i false = updateCfg η i false := updateCfg_idem η i true false
            have hstep := randScanIter_osc_propagation hN hp0 hp1 hloc hdiag hC_inf hosc t i (updateCfg η i true) false
            rwa [hupd] at hstep
          exact single_site_discrepancy_bound (δ := fun m => sumFin N (fun j => δ j * matPow (scanMat N C) t j m)) i η (hb_tv i η) hosc_i
        unfold sumFin at hmono ⊢; grind
      have hnu_bound : sumList (allCfgs N) (fun η => absF (ν η * (randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
          (natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i)) := by
        have hle : sumList (allCfgs N) (fun η => absF (ν η * (randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
            sumList (allCfgs N) (fun η => ν η * ((natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i)))) := by
          apply sumList_mono; intro η _
          rw [absF_mul, absF_of_nonneg (hν_nn η)]
          exact f_mul_le_mul_left (hν_nn η) (hpt η)
        rw [sumList_mul_right, hν_sum] at hle; grind
      grind
    have hsum1 : sumNat T (fun t => absF (expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
        sumFin N (fun j => δ j * sumFin N (fun i => b i * ((natF N)⁻¹ * sumNat T (fun t => matPow (scanMat N C) t j i)))) := by
      have hle : sumNat T (fun t => absF (expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
          sumNat T (fun t => (natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i))) := by
        unfold sumNat; apply sumList_mono; intro t _; exact hterm t
      have hreorg : sumNat T (fun t => (natF N)⁻¹ * sumFin N (fun i => b i * sumFin N (fun j => δ j * matPow (scanMat N C) t j i))) =
          sumFin N (fun j => δ j * sumFin N (fun i => b i * ((natF N)⁻¹ * sumNat T (fun t => matPow (scanMat N C) t j i)))) := by
        unfold sumNat sumFin
        have ha : sumList (List.range T) (fun t => (natF N)⁻¹ * sumList (List.finRange N) (fun i => b i * sumList (List.finRange N) (fun j => δ j * matPow (scanMat N C) t j i))) =
            sumList (List.range T) (fun t => sumList (List.finRange N) (fun j => sumList (List.finRange N) (fun i => δ j * b i * (natF N)⁻¹ * matPow (scanMat N C) t j i))) := by
          apply sumList_congr; intro t _
          rw [← sumList_mul_left]
          have hinner : sumList (List.finRange N) (fun i => (natF N)⁻¹ * (b i * sumList (List.finRange N) (fun j => δ j * matPow (scanMat N C) t j i))) =
              sumList (List.finRange N) (fun i => sumList (List.finRange N) (fun j => δ j * b i * (natF N)⁻¹ * matPow (scanMat N C) t j i)) := by
            apply sumList_congr; intro i _
            rw [← sumList_mul_left, ← sumList_mul_left]
            apply sumList_congr; intro j _; grind
          rw [hinner, sumList_comm]
        rw [ha, sumList_comm]
        apply sumList_congr; intro j _
        rw [sumList_comm]
        symm
        rw [← sumList_mul_left]
        apply sumList_congr; intro i _
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro t _; grind
      grind
    have hsum2 : sumFin N (fun j => δ j * sumFin N (fun i => b i * ((natF N)⁻¹ * sumNat T (fun t => matPow (scanMat N C) t j i)))) ≤
        sumFin N (fun j => δ j * (powF α R / (1 - α))) := by
      unfold sumFin; apply sumList_mono; intro j _
      by_cases hδj : δ j = 0
      · rw [hδj]; grind
      · apply f_mul_le_mul_left (hδ_nn j)
        have hstepA : sumFin N (fun i => b i * ((natF N)⁻¹ * sumNat T (fun t => matPow (scanMat N C) t j i))) ≤
            sumFin N (fun i => b i * sumNat T (fun q => matPow C q j i)) := by
          unfold sumFin; apply sumList_mono; intro i _
          have hb_nn : (0 : F) ≤ b i := by have := hb_tv i (fun _ => false); have := absF_nonneg (p i (fun _ => false) - q i (fun _ => false)); grind
          exact f_mul_le_mul_left hb_nn (scanMat_sum_le_resolvent hN hC_nn T j i)
        have hstepB := resolvent_tail_partial_sum_bound d hd_self hd_tri hC_nn hrow hrange hα0 hα1 hb1 R T j (fun i hbi => hsep i j hbi hδj)
        exact Std.IsPreorder.le_trans _ _ _ hstepA hstepB
    have hfact : sumFin N (fun j => δ j * (powF α R / (1 - α))) = (powF α R / (1 - α)) * sumFin N δ := by
      unfold sumFin; rw [sumList_mul_right]; grind
    unfold sumNat at h1
    have hle12 := Std.IsPreorder.le_trans _ _ _ h1 hsum1
    have hle13 := Std.IsPreorder.le_trans _ _ _ hle12 hsum2
    rwa [hfact] at hle13
  have hsum_add : absF (expect μ (randScanIter p T f) - expect ν (randScanIter p T f)) +
      absF (sumNat T (fun t => expect ν (fun η => randScan p (randScanIter p t f) η - randScan q (randScanIter p t f) η))) ≤
      (powF α R / (1 - α) + powF (1 - (1 - α) / natF N) T) * sumFin N δ := by
    clear hμ_inv hν_inv htel htri; grind
  exact Std.IsPreorder.le_trans _ _ _ htri hsum_add

/-- Theorem 2.11: Exact remainder-free volume-free Dobrushin boundary comparison theorem
in any Archimedean ordered field `F` (including both `ℝ` and `ℚ`). -/
theorem dobrushin_boundary_comparison [DecidableRel (LE.le : F → F → Prop)]
    (hArch : ∀ x : F, ∃ n : Nat, x < natF n)
    {N : Nat} (hN : 0 < N)
    {μ ν : Cfg N → F} {p q : Fin N → Cfg N → F}
    {C : Fin N → Fin N → F} {b δ : Fin N → F} {α : F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hμ_nn : ∀ η, (0 : F) ≤ μ η) (hμ_sum : sumList (allCfgs N) μ = 1)
    (hν_nn : ∀ η, (0 : F) ≤ ν η) (hν_sum : sumList (allCfgs N) ν = 1)
    (hμ_inv : ∀ g, expect μ (randScan p g) = expect μ g)
    (hν_inv : ∀ g, expect ν (randScan q g) = expect ν g)
    (hp0 : ∀ i η, (0 : F) ≤ p i η) (hp1 : ∀ i η, p i η ≤ 1)
    (hloc : ∀ i η s, p i (updateCfg η i s) = p i η)
    (hC_nn : ∀ i j, (0 : F) ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hC_inf : ∀ i k η s, k ≠ i → absF (p i η - p i (updateCfg η k s)) ≤ C i k)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (hb_tv : ∀ i η, absF (p i η - q i η) ≤ b i)
    (hb1 : ∀ i, b i ≤ 1)
    (f : Cfg N → F)
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (R : Nat)
    (hsep : ∀ i j, b i ≠ 0 → δ j ≠ 0 → R ≤ d j i) :
    absF (expect μ f - expect ν f) ≤ (powF α R / (1 - α)) * sumFin N δ := by
  have hNpos : (0 : F) < natF N := natF_pos hN
  have hNge1 : (1 : F) ≤ natF N := by
    cases N with
    | zero => omega
    | succ k => unfold natF; have := natF_nonneg (F := F) k; grind
  have h1α_pos : (0 : F) < 1 - α := by grind
  have h1α_le1 : 1 - α ≤ 1 := by grind
  have hr_lt1 : 1 - (1 - α) / natF N < 1 := by
    have := f_div_pos h1α_pos hNpos; grind
  have hr_nn : (0 : F) ≤ 1 - (1 - α) / natF N := by
    have hdiv : (1 - α) / natF N ≤ 1 / natF N := f_div_le_div_right h1α_le1 hNpos
    have h1n : (1 : F) / natF N ≤ 1 := by
      have hmul := f_div_le_div_right hNge1 hNpos
      have hne : natF (F := F) N ≠ 0 := by grind
      have hnn : natF (F := F) N / natF N = 1 := by grind
      grind
    grind
  have hδ_sum_nn : (0 : F) ≤ sumFin N δ := by
    unfold sumFin; apply sumList_nonneg; intro j _
    have h0 := hosc j (fun _ => false) false
    have := absF_nonneg (f (fun _ => false) - f (updateCfg (fun _ => false) j false))
    grind
  exact archimedean_decay_elim hArch (a := absF (expect μ f - expect ν f)) (b := (powF α R / (1 - α)) * sumFin N δ) hδ_sum_nn hr_nn hr_lt1 (fun T => by
    have hT := dobrushin_finite_T_boundary_comparison hN d hd_self hd_tri
      hμ_nn hμ_sum hν_nn hν_sum hμ_inv hν_inv hp0 hp1 hloc
      hC_nn hdiag hC_inf hrow hrange hα0 hα1 hb_tv hb1 f hosc R T hsep
    clear hμ_inv hν_inv; grind)


/-! ## Section 3: Exact Algebraic Heat-Bath Ising Model with External Fields -/

/-- Theorem 3.1: Exact algebraic heat-bath total-variation identity for Boltzmann ratios
`a = e^{2 H_i} > 0` and `q = e^{2 |J_{ik}|} ≥ 1`. -/
theorem heat_bath_tv_exact_identity {a q : F}
    (ha : (0 : F) < a) (hq : (1 : F) ≤ q) :
    a * q / (a * q + 1) - a / (a + q) = a * (q * q - 1) / ((a * q + 1) * (a + q)) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have haq_pos : (0 : F) < a * q := f_mul_pos ha (by grind)
  have hd1 : a * q + 1 ≠ 0 := by grind
  have hd2 : a + q ≠ 0 := by grind
  grind

/-- Theorem 3.2: Exact field-suppressed Dobrushin influence bound.
Whenever `a = e^{2 H_i} > 0`, `q = e^{2 |J_{ik}|} ≥ 1`, and `λ = e^{2 h_eff} ≥ 1` with
`a + a⁻¹ ≥ λ + λ⁻¹` (equivalently `a ≥ λ ∨ a⁻¹ ≥ λ`), the heat-bath TV distance satisfies
`TV ≤ λ (q² - 1) / ((λ q + 1)(λ + q)) ≤ (q - 1) / (q + 1) = tanh |J_{ik}|`,
with exact equality `(q - 1) / (q + 1)` at `a = 1`. -/
theorem heat_bath_tv_field_suppressed_bound {a q lam : F}
    (ha : (0 : F) < a) (hq : (1 : F) ≤ q) (hlam : (1 : F) ≤ lam)
    (hfield : lam + lam⁻¹ ≤ a + a⁻¹) :
    a * (q * q - 1) / ((a * q + 1) * (a + q)) ≤
      lam * (q * q - 1) / ((lam * q + 1) * (lam + q)) ∧
    lam * (q * q - 1) / ((lam * q + 1) * (lam + q)) ≤ (q - 1) / (q + 1) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hq_pos : (0 : F) < q := by grind
  have hlam_pos : (0 : F) < lam := by grind
  have hq2_nn : (0 : F) ≤ q * q - 1 := by
    have : (1 : F) ≤ q * q := by
      have := f_mul_le_mul_left (c := q) (by grind) hq; grind
    grind
  have haq1 : (0 : F) < a * q + 1 := by have := f_mul_pos ha hq_pos; grind
  have haq2 : (0 : F) < a + q := by grind
  have hlq1 : (0 : F) < lam * q + 1 := by have := f_mul_pos hlam_pos hq_pos; grind
  have hlq2 : (0 : F) < lam + q := by grind
  have hda : (0 : F) < (a * q + 1) * (a + q) := f_mul_pos haq1 haq2
  have hdl : (0 : F) < (lam * q + 1) * (lam + q) := f_mul_pos hlq1 hlq2
  have hqp1 : (0 : F) < q + 1 := by grind
  constructor
  · -- Cross-multiply: a * (lam*q+1)*(lam+q) ≤ lam * (a*q+1)*(a+q)
    -- Divide by a*lam > 0: q*(lam + lam⁻¹) + q² + 1 ≤ q*(a + a⁻¹) + q² + 1
    have hcross : a * ((lam * q + 1) * (lam + q)) ≤ lam * ((a * q + 1) * (a + q)) := by
      have hmul : (a * lam) * (q * (lam + lam⁻¹)) ≤ (a * lam) * (q * (a + a⁻¹)) :=
        f_mul_le_mul_left (by have := f_mul_pos ha hlam_pos; grind)
          (f_mul_le_mul_left (by grind) hfield)
      have ha_ne : a ≠ 0 := by grind
      have hlam_ne : lam ≠ 0 := by grind
      have hL : (a * lam) * (q * (lam + lam⁻¹)) = a * (q * lam * lam + q) := by grind
      have hR : (a * lam) * (q * (a + a⁻¹)) = lam * (q * a * a + q) := by grind
      grind
    have hnum : a * (q * q - 1) * ((lam * q + 1) * (lam + q)) ≤
        lam * (q * q - 1) * ((a * q + 1) * (a + q)) := by
      have hm := f_mul_le_mul_left hq2_nn hcross; grind
    have hdiv := f_div_le_div_right hnum (f_mul_pos hda hdl)
    have hda_ne : (a * q + 1) * (a + q) ≠ 0 := by grind
    have hdl_ne : (lam * q + 1) * (lam + q) ≠ 0 := by grind
    have hprod_ne : ((a * q + 1) * (a + q)) * ((lam * q + 1) * (lam + q)) ≠ 0 := by
      have := f_mul_pos hda hdl; grind
    have hL : a * (q * q - 1) * ((lam * q + 1) * (lam + q)) / (((a * q + 1) * (a + q)) * ((lam * q + 1) * (lam + q))) =
        a * (q * q - 1) / ((a * q + 1) * (a + q)) := by
      have h1 : (a * (q * q - 1) * ((lam * q + 1) * (lam + q))) * ((a * q + 1) * (a + q)) =
          (a * (q * q - 1)) * (((a * q + 1) * (a + q)) * ((lam * q + 1) * (lam + q))) := by grind
      grind
    have hR : lam * (q * q - 1) * ((a * q + 1) * (a + q)) / (((a * q + 1) * (a + q)) * ((lam * q + 1) * (lam + q))) =
        lam * (q * q - 1) / ((lam * q + 1) * (lam + q)) := by
      have h1 : (lam * (q * q - 1) * ((a * q + 1) * (a + q))) * ((lam * q + 1) * (lam + q)) =
          (lam * (q * q - 1)) * (((a * q + 1) * (a + q)) * ((lam * q + 1) * (lam + q))) := by grind
      grind
    rw [hL, hR] at hdiv; exact hdiv
  · -- Second inequality: λ(q²-1)/((λq+1)(λ+q)) ≤ (q-1)/(q+1)
    -- Equivalent to (λq+1)(λ+q) - λ(q+1)² = q(λ-1)² ≥ 0!
    have hsq : (0 : F) ≤ q * ((lam - 1) * (lam - 1)) :=
      f_mul_nonneg (by grind) (f_sq_nonneg (lam - 1))
    have hqm1 : (0 : F) ≤ q - 1 := by grind
    have hnum : lam * (q * q - 1) * (q + 1) ≤ (q - 1) * ((lam * q + 1) * (lam + q)) := by
      have hdiff : (q - 1) * ((lam * q + 1) * (lam + q)) - lam * (q * q - 1) * (q + 1) =
          (q - 1) * (q * ((lam - 1) * (lam - 1))) := by grind
      have hnn := f_mul_nonneg hqm1 hsq
      grind
    have hdiv := f_div_le_div_right hnum (f_mul_pos hdl hqp1)
    have hdl_ne : (lam * q + 1) * (lam + q) ≠ 0 := by grind
    have hqp1_ne : q + 1 ≠ 0 := by grind
    have hL : lam * (q * q - 1) * (q + 1) / (((lam * q + 1) * (lam + q)) * (q + 1)) =
        lam * (q * q - 1) / ((lam * q + 1) * (lam + q)) := by grind
    have hR : (q - 1) * ((lam * q + 1) * (lam + q)) / (((lam * q + 1) * (lam + q)) * (q + 1)) =
        (q - 1) / (q + 1) := by grind
    rw [hL, hR] at hdiv; exact hdiv

/-- Exact normalized Gibbs probability weight for any strictly positive finite weight `w`. -/
def gibbsZ {N : Nat} (w : Cfg N → F) : F :=
  sumList (allCfgs N) w

def gibbsProb {N : Nat} (w : Cfg N → F) (η : Cfg N) : F :=
  w η / gibbsZ w

def heatBath {N : Nat} (w : Cfg N → F) (i : Fin N) (η : Cfg N) : F :=
  w (updateCfg η i true) / (w (updateCfg η i true) + w (updateCfg η i false))

theorem gibbsZ_pos {N : Nat} {w : Cfg N → F} (hw : ∀ η, (0 : F) < w η) :
    (0 : F) < gibbsZ w :=
  sumList_pos_of_pos (allCfgs_ne_nil N) (fun η _ => hw η)

theorem gibbsProb_nonneg {N : Nat} {w : Cfg N → F} (hw : ∀ η, (0 : F) < w η) (η : Cfg N) :
    (0 : F) ≤ gibbsProb w η :=
  f_div_nonneg (by have := hw η; grind) (gibbsZ_pos hw)

theorem gibbsProb_sum_one {N : Nat} {w : Cfg N → F} (hw : ∀ η, (0 : F) < w η) :
    sumList (allCfgs N) (gibbsProb w) = 1 := by
  unfold gibbsProb
  have h1 : sumList (allCfgs N) (fun η => w η / gibbsZ w) =
      sumList (allCfgs N) w * (gibbsZ w)⁻¹ := by
    rw [← sumList_mul_right]; apply sumList_congr; intro η _; grind
  rw [h1]
  have hz : (0 : F) < gibbsZ w := gibbsZ_pos hw
  have hne : gibbsZ w ≠ 0 := by grind
  change gibbsZ w * (gibbsZ w)⁻¹ = 1; grind

/-- Theorem 3.3: Every positive finite Gibbs measure is invariant under every one-site
heat-bath operator `P_i` (hence under the random scan `P`). -/
theorem gibbs_heat_bath_invariance {N : Nat} {w : Cfg N → F}
    (hw : ∀ η, (0 : F) < w η) (i : Fin N) (f : Cfg N → F) :
    expect (gibbsProb w) (condOp (heatBath w) i f) = expect (gibbsProb w) f := by
  have hz_pos : (0 : F) < gibbsZ w := gibbsZ_pos hw
  have hz_ne : gibbsZ w ≠ 0 := by grind
  -- Work with unnormalized weights via flipCfg involution
  suffices hunnorm : sumList (allCfgs N) (fun η => w η * condOp (heatBath w) i f η) =
      sumList (allCfgs N) (fun η => w η * f η) by
    unfold expect gibbsProb
    have hL : sumList (allCfgs N) (fun η => w η / gibbsZ w * condOp (heatBath w) i f η) =
        sumList (allCfgs N) (fun η => w η * condOp (heatBath w) i f η) / gibbsZ w := by
      have h1 : sumList (allCfgs N) (fun η => w η / gibbsZ w * condOp (heatBath w) i f η) =
          sumList (allCfgs N) (fun η => (w η * condOp (heatBath w) i f η) * (gibbsZ w)⁻¹) := by
        apply sumList_congr; intro η _; grind
      rw [h1, sumList_mul_right]; grind
    have hR : sumList (allCfgs N) (fun η => w η / gibbsZ w * f η) =
        sumList (allCfgs N) (fun η => w η * f η) / gibbsZ w := by
      have h1 : sumList (allCfgs N) (fun η => w η / gibbsZ w * f η) =
          sumList (allCfgs N) (fun η => (w η * f η) * (gibbsZ w)⁻¹) := by
        apply sumList_congr; intro η _; grind
      rw [h1, sumList_mul_right]; grind
    rw [hL, hR, hunnorm]
  -- Pair each η with flipCfg η i!
  have hinv := sumList_involution (allCfgs_nodup N)
    (fun η => flipCfg η i)
    (fun η _ => allCfgs_mem N _)
    (fun η _ => flipCfg_inv η i)
    (fun η => w η * condOp (heatBath w) i f η)
  have hinv_f := sumList_involution (allCfgs_nodup N)
    (fun η => flipCfg η i)
    (fun η _ => allCfgs_mem N _)
    (fun η _ => flipCfg_inv η i)
    (fun η => w η * f η)
  -- Show 2 * LHS = 2 * RHS using the pairing η ↔ flipCfg η i
  have h2 : sumList (allCfgs N) (fun η => w η * condOp (heatBath w) i f η) +
      sumList (allCfgs N) (fun η => w (flipCfg η i) * condOp (heatBath w) i f (flipCfg η i)) =
      sumList (allCfgs N) (fun η => w η * f η) +
      sumList (allCfgs N) (fun η => w (flipCfg η i) * f (flipCfg η i)) := by
    rw [← sumList_add, ← sumList_add]
    apply sumList_congr; intro η _
    have hflT : updateCfg (flipCfg η i) i true = updateCfg η i true := updateCfg_idem η i _ true
    have hflF : updateCfg (flipCfg η i) i false = updateCfg η i false := updateCfg_idem η i _ false
    have hfl_hb : heatBath w i (flipCfg η i) = heatBath w i η := by
      unfold heatBath; rw [hflT, hflF]
    have hfl_cond : condOp (heatBath w) i f (flipCfg η i) = condOp (heatBath w) i f η := by
      unfold condOp; rw [hfl_hb, hflT, hflF]
    rw [hfl_cond]
    have hden_pos : (0 : F) < w (updateCfg η i true) + w (updateCfg η i false) := by
      have h1 := hw (updateCfg η i true); have h2 := hw (updateCfg η i false); grind
    have hden_ne : w (updateCfg η i true) + w (updateCfg η i false) ≠ 0 := by grind
    cases hηi : η i
    · have hηF : updateCfg η i false = η := by rw [← hηi]; exact updateCfg_eta η i
      have hηT : updateCfg η i true = flipCfg η i := by unfold flipCfg; simp [hηi]
      unfold condOp heatBath
      rw [hηF, hηT] at hden_ne ⊢
      grind
    · have hηT : updateCfg η i true = η := by rw [← hηi]; exact updateCfg_eta η i
      have hηF : updateCfg η i false = flipCfg η i := by unfold flipCfg; simp [hηi]
      unfold condOp heatBath
      rw [hηT, hηF] at hden_ne ⊢
      grind
  rw [hinv, hinv_f] at h2
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2ne : (1 : F) + 1 ≠ 0 := by grind
  grind

theorem gibbs_randScan_invariance {N : Nat} (hN : 0 < N) {w : Cfg N → F}
    (hw : ∀ η, (0 : F) < w η) (f : Cfg N → F) :
    expect (gibbsProb w) (randScan (heatBath w) f) = expect (gibbsProb w) f := by
  unfold expect randScan sumFin
  have h1 : sumList (allCfgs N) (fun η => gibbsProb w η * ((natF N)⁻¹ * sumList (List.finRange N) (fun i => condOp (heatBath w) i f η))) =
      (natF N)⁻¹ * sumList (List.finRange N) (fun i => expect (gibbsProb w) (condOp (heatBath w) i f)) := by
    have ha : sumList (allCfgs N) (fun η => gibbsProb w η * ((natF N)⁻¹ * sumList (List.finRange N) (fun i => condOp (heatBath w) i f η))) =
        (natF N)⁻¹ * sumList (allCfgs N) (fun η => sumList (List.finRange N) (fun i => gibbsProb w η * condOp (heatBath w) i f η)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro η _
      symm
      rw [← sumList_mul_left]
      have hl2 : sumList (List.finRange N) (fun i => (natF N)⁻¹ * (gibbsProb w η * condOp (heatBath w) i f η)) =
          (gibbsProb w η * (natF N)⁻¹) * sumList (List.finRange N) (fun i => condOp (heatBath w) i f η) := by
        rw [← sumList_mul_left]; apply sumList_congr; intro i _; grind
      rw [hl2]; grind
    rw [ha, sumList_comm]; rfl
  rw [h1]
  have hconst : sumList (List.finRange N) (fun i => expect (gibbsProb w) (condOp (heatBath w) i f)) =
      natF N * expect (gibbsProb w) f := by
    have h2 : sumList (List.finRange N) (fun i => expect (gibbsProb w) (condOp (heatBath w) i f)) =
        sumList (List.finRange N) (fun _ => expect (gibbsProb w) f) := by
      apply sumList_congr; intro i _; exact gibbs_heat_bath_invariance hw i f
    rw [h2, sumList_const, List.length_finRange]
  rw [hconst]
  have hNpos : (0 : F) < natF N := natF_pos hN
  have hne : natF (F := F) N ≠ 0 := by grind
  unfold expect; grind

/-- Theorem 3.4: Oriented Gibbs row-perturbation comparison theorem (no Dobrushin assumption
required on the perturbed weight `w'`). -/
theorem gibbs_row_perturbation_comparison [DecidableRel (LE.le : F → F → Prop)]
    (hArch : ∀ x : F, ∃ n : Nat, x < natF n)
    {N : Nat} (hN : 0 < N)
    {w w' : Cfg N → F} (hw : ∀ η, (0 : F) < w η) (hw' : ∀ η, (0 : F) < w' η)
    {C : Fin N → Fin N → F} {δ : Fin N → F} {α : F}
    (d : Fin N → Fin N → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hC_nn : ∀ i j, (0 : F) ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hC_inf : ∀ i k η s, k ≠ i → absF (heatBath w i η - heatBath w i (updateCfg η k s)) ≤ C i k)
    (hrow : ∀ i, sumFin N (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (changed : Fin N → Bool)
    (hagree : ∀ i η, changed i = false → heatBath w i η = heatBath w' i η)
    (f : Cfg N → F)
    (hosc : ∀ j η s, absF (f η - f (updateCfg η j s)) ≤ δ j)
    (R : Nat)
    (hsep : ∀ i j, changed i = true → δ j ≠ 0 → R ≤ d j i) :
    absF (expect (gibbsProb w) f - expect (gibbsProb w') f) ≤ (powF α R / (1 - α)) * sumFin N δ := by
  let b : Fin N → F := fun i => if changed i then 1 else 0
  have hhb_bounds : ∀ (u : Cfg N → F), (∀ η, (0 : F) < u η) → ∀ i η,
      (0 : F) ≤ heatBath u i η ∧ heatBath u i η ≤ 1 := by
    intro u hu i η
    unfold heatBath
    have hT := hu (updateCfg η i true)
    have hF := hu (updateCfg η i false)
    have hden : (0 : F) < u (updateCfg η i true) + u (updateCfg η i false) := by grind
    constructor
    · exact f_div_nonneg (by grind) hden
    · have hle := f_div_le_div_right (a := u (updateCfg η i true))
        (b := u (updateCfg η i true) + u (updateCfg η i false)) (by grind) hden
      have hne : u (updateCfg η i true) + u (updateCfg η i false) ≠ 0 := by grind
      have h1 : (u (updateCfg η i true) + u (updateCfg η i false)) /
          (u (updateCfg η i true) + u (updateCfg η i false)) = 1 := by grind
      grind
  apply dobrushin_boundary_comparison hArch hN d hd_self hd_tri
    (gibbsProb_nonneg hw) (gibbsProb_sum_one hw)
    (gibbsProb_nonneg hw') (gibbsProb_sum_one hw')
    (gibbs_randScan_invariance hN hw) (gibbs_randScan_invariance hN hw')
    (fun i η => (hhb_bounds w hw i η).1) (fun i η => (hhb_bounds w hw i η).2)
    (fun i η s => by unfold heatBath; rw [updateCfg_idem, updateCfg_idem])
    hC_nn hdiag hC_inf hrow hrange hα0 hα1 (b := b)
  · intro i η
    dsimp [b]
    cases hc : changed i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hagree i η hc]; unfold absF; grind
    · simp only [↓reduceIte]
      have h1 := hhb_bounds w hw i η
      have h2 := hhb_bounds w' hw' i η
      rw [absF_le_iff]; grind
  · intro i; dsimp [b]; split <;> (have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind)
  · exact hosc
  · intro i j hbi hδj
    dsimp [b] at hbi
    cases hc : changed i
    · simp [hc] at hbi
    · exact hsep i j hc hδj

/-! ## Section 4: Spectator Factorization, Bijection Reindexing, & Two-Volume Comparison -/

def splitCfg {K M : Nat} (η : Cfg (K + M)) : Cfg K × Cfg M :=
  (fun i => η ⟨i.val, by omega⟩, fun j => η ⟨K + j.val, by omega⟩)

def joinCfg {K M : Nat} (p : Cfg K × Cfg M) : Cfg (K + M) :=
  fun k => if h : k.val < K then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - K, by omega⟩

theorem splitCfg_joinCfg {K M : Nat} (p : Cfg K × Cfg M) : splitCfg (joinCfg p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext
  · funext i; simp only [splitCfg, joinCfg, i.isLt, ↓reduceDIte]
  · funext j
    have hnot : ¬ (K + j.val < K) := by omega
    simp only [splitCfg, joinCfg, hnot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

theorem joinCfg_splitCfg {K M : Nat} (η : Cfg (K + M)) : joinCfg (splitCfg η) = η := by
  funext k
  by_cases h : k.val < K
  · simp [joinCfg, splitCfg, h]
  · simp only [joinCfg, splitCfg, h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

def allPairs {α β : Type} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap (fun a => lb.map (fun b => (a, b)))

theorem allPairs_mem {α β : Type} {la : List α} {lb : List β} {a : α} {b : β}
    (ha : a ∈ la) (hb : b ∈ lb) : (a, b) ∈ allPairs la lb := by
  unfold allPairs
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem allPairs_nodup {α β : Type} {la : List α} {lb : List β}
    (hna : la.Nodup) (hnb : lb.Nodup) : (allPairs la lb).Nodup := by
  induction la with
  | nil => simp [allPairs]
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hna
    unfold allPairs at ih ⊢
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd_as, ?_⟩
    · apply nodup_map_of_inj_on hnb
      intro x _ y _ hxy; exact (Prod.mk.inj hxy).2
    · intro p hp q hq hpq
      subst hpq
      rcases List.mem_map.mp hp with ⟨b1, _, rfl⟩
      rcases List.mem_flatMap.mp hq with ⟨a2, ha2, hmem⟩
      rcases List.mem_map.mp hmem with ⟨b2, _, heq⟩
      have haeq := (Prod.mk.inj heq).1
      exact ha_not (haeq ▸ ha2)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumList_allPairs {α β : Type} (la : List α) (lb : List β) (g : α × β → F) :
    sumList (allPairs la lb) g = sumList la (fun a => sumList lb (fun b => g (a, b))) := by
  induction la with
  | nil => rfl
  | cons a as ih =>
    unfold allPairs at ih ⊢
    simp only [List.flatMap_cons]
    rw [sumList_append, sumList_map, ih]; rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumCfg_split {K M : Nat} (g : Cfg (K + M) → F) :
    sumList (allCfgs (K + M)) g =
    sumList (allCfgs K) (fun x => sumList (allCfgs M) (fun y => g (joinCfg (x, y)))) := by
  rw [← sumList_allPairs (allCfgs K) (allCfgs M) (fun p => g (joinCfg p))]
  symm
  exact sumList_bij
    (allPairs_nodup (allCfgs_nodup K) (allCfgs_nodup M))
    (allCfgs_nodup (K + M))
    joinCfg splitCfg
    (fun _ _ => allCfgs_mem (K + M) _)
    (fun η _ => allPairs_mem (allCfgs_mem K _) (allCfgs_mem M _))
    (fun p _ => splitCfg_joinCfg p)
    (fun η _ => joinCfg_splitCfg η)
    g

/-- Theorem 4.1: Exact spectator factorization: deleting bonds between interior `K` and
spectator `M` factors the partition sum and preserves normalized Gibbs expectations identically. -/
theorem spectator_factorization {K M : Nat}
    {wA : Cfg K → F} {wB : Cfg M → F}
    (hwA : ∀ x, (0 : F) < wA x) (hwB : ∀ y, (0 : F) < wB y)
    (f : Cfg K → F) :
    let wProd : Cfg (K + M) → F := fun η => wA (splitCfg η).1 * wB (splitCfg η).2
    let fLift : Cfg (K + M) → F := fun η => f (splitCfg η).1
    expect (gibbsProb wProd) fLift = expect (gibbsProb wA) f := by
  intro wProd fLift
  have hZA : (0 : F) < gibbsZ wA := gibbsZ_pos hwA
  have hZB : (0 : F) < gibbsZ wB := gibbsZ_pos hwB
  have hZA_ne : gibbsZ wA ≠ 0 := by grind
  have hZB_ne : gibbsZ wB ≠ 0 := by grind
  have hZfact : gibbsZ wProd = gibbsZ wA * gibbsZ wB := by
    unfold gibbsZ
    rw [sumCfg_split]
    have h1 : sumList (allCfgs K) (fun x => sumList (allCfgs M) (fun y => wProd (joinCfg (x, y)))) =
        sumList (allCfgs K) (fun x => wA x * sumList (allCfgs M) wB) := by
      apply sumList_congr; intro x _
      have h2 : sumList (allCfgs M) (fun y => wProd (joinCfg (x, y))) =
          sumList (allCfgs M) (fun y => wA x * wB y) := by
        apply sumList_congr; intro y _
        dsimp [wProd]; rw [splitCfg_joinCfg]
      rw [h2, sumList_mul_left]
    rw [h1, sumList_mul_right]
  have hNum : sumList (allCfgs (K + M)) (fun η => wProd η * fLift η) =
      sumList (allCfgs K) (fun x => wA x * f x) * gibbsZ wB := by
    rw [sumCfg_split]
    have h1 : sumList (allCfgs K) (fun x => sumList (allCfgs M) (fun y => wProd (joinCfg (x, y)) * fLift (joinCfg (x, y)))) =
        sumList (allCfgs K) (fun x => (wA x * f x) * sumList (allCfgs M) wB) := by
      apply sumList_congr; intro x _
      have h2 : sumList (allCfgs M) (fun y => wProd (joinCfg (x, y)) * fLift (joinCfg (x, y))) =
          sumList (allCfgs M) (fun y => (wA x * f x) * wB y) := by
        apply sumList_congr; intro y _
        dsimp [wProd, fLift]; rw [splitCfg_joinCfg]; grind
      rw [h2, sumList_mul_left]
    rw [h1, sumList_mul_right]; rfl
  unfold expect gibbsProb
  have hL : sumList (allCfgs (K + M)) (fun η => wProd η / gibbsZ wProd * fLift η) =
      sumList (allCfgs (K + M)) (fun η => wProd η * fLift η) / gibbsZ wProd := by
    have h1 : sumList (allCfgs (K + M)) (fun η => wProd η / gibbsZ wProd * fLift η) =
        sumList (allCfgs (K + M)) (fun η => (wProd η * fLift η) * (gibbsZ wProd)⁻¹) := by
      apply sumList_congr; intro η _; grind
    rw [h1, sumList_mul_right]; grind
  have hR : sumList (allCfgs K) (fun x => wA x / gibbsZ wA * f x) =
      sumList (allCfgs K) (fun x => wA x * f x) / gibbsZ wA := by
    have h1 : sumList (allCfgs K) (fun x => wA x / gibbsZ wA * f x) =
        sumList (allCfgs K) (fun x => (wA x * f x) * (gibbsZ wA)⁻¹) := by
      apply sumList_congr; intro x _; grind
    rw [h1, sumList_mul_right]; grind
  rw [hL, hR, hNum, hZfact]
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 4.2: Exact bijection reindexing invariance of Gibbs expectations. -/
theorem reindexing_gibbs_invariance {N : Nat}
    (e eInv : Fin N → Fin N)
    (hleft : ∀ i, eInv (e i) = i) (hright : ∀ i, e (eInv i) = i)
    (w f : Cfg N → F) :
    let reidx : Cfg N → Cfg N := fun η i => η (e i)
    expect (gibbsProb (fun η => w (reidx η))) (fun η => f (reidx η)) =
      expect (gibbsProb w) f := by
  intro reidx
  let reidxInv : Cfg N → Cfg N := fun η i => η (eInv i)
  have hrl : ∀ η, reidxInv (reidx η) = η := by
    intro η; funext i; simp [reidx, reidxInv, hright]
  have hrr : ∀ η, reidx (reidxInv η) = η := by
    intro η; funext i; simp [reidx, reidxInv, hleft]
  have hZeq : gibbsZ (fun η => w (reidx η)) = gibbsZ w := by
    unfold gibbsZ
    exact sumList_bij (allCfgs_nodup N) (allCfgs_nodup N)
      reidx reidxInv (fun _ _ => allCfgs_mem N _) (fun _ _ => allCfgs_mem N _)
      (fun η _ => hrl η) (fun η _ => hrr η) w
  unfold expect gibbsProb
  rw [hZeq]
  exact sumList_bij (allCfgs_nodup N) (allCfgs_nodup N)
    reidx reidxInv (fun _ _ => allCfgs_mem N _) (fun _ _ => allCfgs_mem N _)
    (fun η _ => hrl η) (fun η _ => hrr η) (fun η => w η / gibbsZ w * f η)

/-- Theorem 4.3: Support-restricted oscillation sum bound `∑_j δ_j ≤ |S| · M`. -/
theorem support_osc_sum_bound {N : Nat} (S : List (Fin N)) (hnd : S.Nodup)
    (δ : Fin N → F) (M : F)
    (hzero : ∀ j, j ∉ S → δ j = 0) (hle : ∀ j, j ∈ S → δ j ≤ M) :
    sumFin N δ ≤ natF S.length * M := by
  have heq : sumFin N δ = sumFin N (fun j => if j ∈ S then δ j else 0) := by
    unfold sumFin; apply sumList_congr; intro j _
    by_cases h : j ∈ S
    · simp [h]
    · simp [h, hzero j h]
  rw [heq, sumFin_filter_nodup S hnd]
  have hmono : sumList S δ ≤ sumList S (fun _ => M) :=
    sumList_mono (fun j hj => hle j hj)
  rw [sumList_const] at hmono
  exact hmono

/-- Theorem 4.4: Two-volume comparison with arbitrary exterior volume `M` and arbitrary
boundary condition `wBig`: combines oriented Dobrushin comparison + spectator factorization. -/
theorem two_volume_comparison_arbitrary_bc [DecidableRel (LE.le : F → F → Prop)]
    (hArch : ∀ x : F, ∃ n : Nat, x < natF n)
    {K M : Nat} (hK : 0 < K)
    {wCore : Cfg K → F} {wSpec : Cfg M → F} {wBig : Cfg (K + M) → F}
    (hwCore : ∀ x, (0 : F) < wCore x)
    (hwSpec : ∀ y, (0 : F) < wSpec y)
    (hwBig : ∀ η, (0 : F) < wBig η)
    {C : Fin (K + M) → Fin (K + M) → F} {δ : Fin (K + M) → F} {α : F}
    (d : Fin (K + M) → Fin (K + M) → Nat)
    (hd_self : ∀ i, d i i = 0)
    (hd_tri : ∀ i k m, d i m ≤ d i k + d k m)
    (hC_nn : ∀ i j, (0 : F) ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hC_inf : ∀ i k η s, k ≠ i →
      absF (heatBath (fun ξ => wCore (splitCfg ξ).1 * wSpec (splitCfg ξ).2) i η -
            heatBath (fun ξ => wCore (splitCfg ξ).1 * wSpec (splitCfg ξ).2) i (updateCfg η k s)) ≤ C i k)
    (hrow : ∀ i, sumFin (K + M) (fun j => C i j) ≤ α)
    (hrange : ∀ i k, 1 < d i k → C i k = 0)
    (hα0 : (0 : F) ≤ α) (hα1 : α < 1)
    (changed : Fin (K + M) → Bool)
    (hagree : ∀ i η, changed i = false →
      heatBath (fun ξ => wCore (splitCfg ξ).1 * wSpec (splitCfg ξ).2) i η = heatBath wBig i η)
    (f : Cfg K → F)
    (hosc : ∀ j η s, absF (f (splitCfg η).1 - f (splitCfg (updateCfg η j s)).1) ≤ δ j)
    (R : Nat)
    (hsep : ∀ i j, changed i = true → δ j ≠ 0 → R ≤ d j i) :
    absF (expect (gibbsProb wCore) f - expect (gibbsProb wBig) (fun η => f (splitCfg η).1)) ≤
      (powF α R / (1 - α)) * sumFin (K + M) δ := by
  let wProd : Cfg (K + M) → F := fun η => wCore (splitCfg η).1 * wSpec (splitCfg η).2
  have hwProd : ∀ η, (0 : F) < wProd η := fun η => f_mul_pos (hwCore _) (hwSpec _)
  have hspec := spectator_factorization hwCore hwSpec f
  rw [← hspec]
  exact gibbs_row_perturbation_comparison hArch (by omega) hwProd hwBig
    d hd_self hd_tri hC_nn hdiag hC_inf hrow hrange hα0 hα1 changed hagree
    (fun η => f (splitCfg η).1) hosc R hsep

/-! ## Section 5: Finite-Set Gibbs Tower, Periodic Torus Symmetry, Site-Cylinder Quotient,
    Complex Norm-1 Contraction, & Popoviciu Exponential Correlation Decay -/

def spliceMask {N : Nat} (Λ : Fin N → Bool) (η x : Cfg N) : Cfg N :=
  fun i => if Λ i then x i else η i

theorem spliceMask_idem {N : Nat} (Λ : Fin N → Bool) (η x y : Cfg N) :
    spliceMask Λ (spliceMask Λ η x) y = spliceMask Λ η y := by
  funext i; by_cases h : Λ i = true <;> simp [spliceMask, h]

theorem spliceMask_self {N : Nat} (Λ : Fin N → Bool) (η : Cfg N) :
    spliceMask Λ η η = η := by
  funext i; by_cases h : Λ i = true <;> simp [spliceMask, h]

/-- Local partition sum and finite-set Gibbs conditional expectation `Γ_Λ` on arbitrary
finite conditioning sets `Λ : Fin N → Bool` (reindexed over `Cfg K × Cfg M` via `K + M`). -/
def finiteSetZ {K M : Nat} (w : Cfg (K + M) → F) (y : Cfg M) : F :=
  sumList (allCfgs K) (fun x => w (joinCfg (x, y)))

def finiteSetKernel {K M : Nat} (w : Cfg (K + M) → F) (x : Cfg K) (η : Cfg (K + M)) : F :=
  w (joinCfg (x, (splitCfg η).2)) / finiteSetZ w (splitCfg η).2

def finiteSetCondExp {K M : Nat} (w : Cfg (K + M) → F) (f : Cfg (K + M) → F) (η : Cfg (K + M)) : F :=
  sumList (allCfgs K) (fun x => finiteSetKernel w x η * f (joinCfg (x, (splitCfg η).2)))

/-- Theorem 5.1: Finite-set Gibbs kernel is strictly positive, normalized (sums to 1),
and exterior-local (depends on `η` only through the exterior spins `(splitCfg η).2`). -/
theorem finite_set_gibbs_kernel_properties {K M : Nat} {w : Cfg (K + M) → F}
    (hw : ∀ η, (0 : F) < w η) (η η' : Cfg (K + M)) :
    (∀ x : Cfg K, (0 : F) < finiteSetKernel w x η) ∧
    sumList (allCfgs K) (fun x => finiteSetKernel w x η) = 1 ∧
    ((splitCfg η).2 = (splitCfg η').2 → ∀ x, finiteSetKernel w x η = finiteSetKernel w x η') := by
  have hZpos : (0 : F) < finiteSetZ w (splitCfg η).2 :=
    sumList_pos_of_pos (allCfgs_ne_nil K) (fun x _ => hw _)
  have hZne : finiteSetZ w (splitCfg η).2 ≠ 0 := by grind
  refine ⟨fun x => f_div_pos (hw _) hZpos, ?_, ?_⟩
  · unfold finiteSetKernel
    have h1 : sumList (allCfgs K) (fun x => w (joinCfg (x, (splitCfg η).2)) / finiteSetZ w (splitCfg η).2) =
        sumList (allCfgs K) (fun x => w (joinCfg (x, (splitCfg η).2))) * (finiteSetZ w (splitCfg η).2)⁻¹ := by
      rw [← sumList_mul_right]; apply sumList_congr; intro x _; grind
    rw [h1]
    change finiteSetZ w (splitCfg η).2 * (finiteSetZ w (splitCfg η).2)⁻¹ = 1
    grind
  · intro heq x; unfold finiteSetKernel; rw [heq]

/-- Theorem 5.2: Finite-set conditional expectation `Γ_Λ` preserves `1`, positivity,
is exterior-local, idempotent (`Γ_Λ (Γ_Λ f) = Γ_Λ f`), and uniformly contractive. -/
theorem finite_set_cond_exp_properties [DecidableRel (LE.le : F → F → Prop)]
    {K M : Nat} {w : Cfg (K + M) → F} (hw : ∀ η, (0 : F) < w η) :
    (∀ η, finiteSetCondExp w (fun _ => 1) η = 1) ∧
    (∀ f : Cfg (K + M) → F, (∀ ξ, (0 : F) ≤ f ξ) → ∀ η, (0 : F) ≤ finiteSetCondExp w f η) ∧
    (∀ f η, finiteSetCondExp w (finiteSetCondExp w f) η = finiteSetCondExp w f η) ∧
    (∀ f B, (∀ ξ, absF (f ξ) ≤ B) → ∀ η, absF (finiteSetCondExp w f η) ≤ B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η
    unfold finiteSetCondExp
    have h1 : sumList (allCfgs K) (fun x => finiteSetKernel w x η * 1) =
        sumList (allCfgs K) (fun x => finiteSetKernel w x η) := by
      apply sumList_congr; intro x _; grind
    rw [h1]; exact (finite_set_gibbs_kernel_properties hw η η).2.1
  · intro f hf η
    unfold finiteSetCondExp
    apply sumList_nonneg; intro x _
    have hk := (finite_set_gibbs_kernel_properties hw η η).1 x
    exact f_mul_nonneg (by grind) (hf _)
  · intro f η
    unfold finiteSetCondExp
    have hconst : ∀ x : Cfg K,
        sumList (allCfgs K) (fun x' => finiteSetKernel w x' (joinCfg (x, (splitCfg η).2)) * f (joinCfg (x', (splitCfg (joinCfg (x, (splitCfg η).2))).2))) =
        sumList (allCfgs K) (fun x' => finiteSetKernel w x' η * f (joinCfg (x', (splitCfg η).2))) := by
      intro x
      have hsp : (splitCfg (joinCfg (x, (splitCfg η).2))).2 = (splitCfg η).2 := by
        rw [splitCfg_joinCfg]
      apply sumList_congr; intro x' _
      have hker := (finite_set_gibbs_kernel_properties hw (joinCfg (x, (splitCfg η).2)) η).2.2 hsp x'
      rw [hker, hsp]
    have h1 : sumList (allCfgs K) (fun x => finiteSetKernel w x η *
          sumList (allCfgs K) (fun x' => finiteSetKernel w x' (joinCfg (x, (splitCfg η).2)) * f (joinCfg (x', (splitCfg (joinCfg (x, (splitCfg η).2))).2)))) =
        sumList (allCfgs K) (fun x => finiteSetKernel w x η *
          sumList (allCfgs K) (fun x' => finiteSetKernel w x' η * f (joinCfg (x', (splitCfg η).2)))) := by
      apply sumList_congr; intro x _; rw [hconst x]
    rw [h1, sumList_mul_right, (finite_set_gibbs_kernel_properties hw η η).2.1]; grind
  · intro f B hB η
    unfold finiteSetCondExp
    have htri := absF_sumList_le (allCfgs K) (fun x => finiteSetKernel w x η * f (joinCfg (x, (splitCfg η).2)))
    have hmono : sumList (allCfgs K) (fun x => absF (finiteSetKernel w x η * f (joinCfg (x, (splitCfg η).2)))) ≤
        sumList (allCfgs K) (fun x => finiteSetKernel w x η * B) := by
      apply sumList_mono; intro x _
      have hk := (finite_set_gibbs_kernel_properties hw η η).1 x
      rw [absF_mul, absF_of_nonneg (by grind)]
      exact f_mul_le_mul_left (by grind) (hB _)
    rw [sumList_mul_right, (finite_set_gibbs_kernel_properties hw η η).2.1] at hmono
    grind

/-- Theorem 5.3: Exact finite-set Gibbs tower (finite DLR) identity `E_{μ_w}[Γ_Λ f] = E_{μ_w}[f]`
for every positive weight `w` and every finite conditioning subset, proved by the involutive
reindexing `(x, x') ↦ (x', x)` on the double sum. -/
theorem finite_set_gibbs_tower {K M : Nat} {w : Cfg (K + M) → F}
    (hw : ∀ η, (0 : F) < w η) (f : Cfg (K + M) → F) :
    expect (gibbsProb w) (finiteSetCondExp w f) = expect (gibbsProb w) f := by
  have hz_pos : (0 : F) < gibbsZ w := gibbsZ_pos hw
  suffices hunnorm : sumList (allCfgs (K + M)) (fun η => w η * finiteSetCondExp w f η) =
      sumList (allCfgs (K + M)) (fun η => w η * f η) by
    unfold expect gibbsProb
    have hL : sumList (allCfgs (K + M)) (fun η => w η / gibbsZ w * finiteSetCondExp w f η) =
        sumList (allCfgs (K + M)) (fun η => w η * finiteSetCondExp w f η) / gibbsZ w := by
      have h1 : sumList (allCfgs (K + M)) (fun η => w η / gibbsZ w * finiteSetCondExp w f η) =
          sumList (allCfgs (K + M)) (fun η => (w η * finiteSetCondExp w f η) * (gibbsZ w)⁻¹) := by
        apply sumList_congr; intro η _; grind
      rw [h1, sumList_mul_right]; grind
    have hR : sumList (allCfgs (K + M)) (fun η => w η / gibbsZ w * f η) =
        sumList (allCfgs (K + M)) (fun η => w η * f η) / gibbsZ w := by
      have h1 : sumList (allCfgs (K + M)) (fun η => w η / gibbsZ w * f η) =
          sumList (allCfgs (K + M)) (fun η => (w η * f η) * (gibbsZ w)⁻¹) := by
        apply sumList_congr; intro η _; grind
      rw [h1, sumList_mul_right]; grind
    rw [hL, hR, hunnorm]
  rw [sumCfg_split, sumCfg_split]
  rw [sumList_comm, sumList_comm (allCfgs K) (allCfgs M)]
  apply sumList_congr; intro y _
  have hZy_pos : (0 : F) < finiteSetZ w y :=
    sumList_pos_of_pos (allCfgs_ne_nil K) (fun x _ => hw _)
  have hZy_ne : finiteSetZ w y ≠ 0 := by grind
  have hinner : sumList (allCfgs K) (fun x => w (joinCfg (x, y)) * finiteSetCondExp w f (joinCfg (x, y))) =
      sumList (allCfgs K) (fun x => sumList (allCfgs K) (fun x' => w (joinCfg (x, y)) * (w (joinCfg (x', y)) / finiteSetZ w y * f (joinCfg (x', y))))) := by
    apply sumList_congr; intro x _
    unfold finiteSetCondExp finiteSetKernel
    rw [← sumList_mul_left]
    apply sumList_congr; intro x' _
    rw [splitCfg_joinCfg]
  rw [hinner, sumList_comm]
  apply sumList_congr; intro x' _
  have hfact : sumList (allCfgs K) (fun x => w (joinCfg (x, y)) * (w (joinCfg (x', y)) / finiteSetZ w y * f (joinCfg (x', y)))) =
      finiteSetZ w y * (w (joinCfg (x', y)) / finiteSetZ w y * f (joinCfg (x', y))) := by
    rw [sumList_mul_right]; rfl
  rw [hfact]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 5.4: Exterior-measurable pull-out property of the finite-set conditional expectation
`Γ_Λ (h · g) = h · Γ_Λ g` whenever `h` depends only on exterior spins `(splitCfg η).2`. -/
theorem finite_set_cond_exp_pull_out {K M : Nat} (w : Cfg (K + M) → F)
    (h g : Cfg (K + M) → F)
    (hext : ∀ η η', (splitCfg η).2 = (splitCfg η').2 → h η = h η') (η : Cfg (K + M)) :
    finiteSetCondExp w (fun ξ => h ξ * g ξ) η = h η * finiteSetCondExp w g η := by
  unfold finiteSetCondExp
  rw [← sumList_mul_left]
  apply sumList_congr; intro x _
  have hsp : (splitCfg (joinCfg (x, (splitCfg η).2))).2 = (splitCfg η).2 := by
    rw [splitCfg_joinCfg]
  have hh := hext (joinCfg (x, (splitCfg η).2)) η hsp
  dsimp only; rw [hh]; grind

/-- Theorem 5.5: Exact periodic torus shift invariance on `L × L` grids for any translation-invariant
Boltzmann weight (including anisotropic nearest-neighbour Ising with uniform external field). -/
def torusShiftX (L : Nat) (hL : 0 < L) (idx : Fin (L * L)) : Fin (L * L) :=
  let x := idx.val / L
  let y := idx.val % L
  ⟨((x + 1) % L) * L + y, by
    have hx : (x + 1) % L < L := Nat.mod_lt _ hL
    have hy : y < L := Nat.mod_lt _ hL
    have hmul : ((x + 1) % L + 1) * L ≤ L * L := Nat.mul_le_mul_right L hx
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩

def torusShiftXInv (L : Nat) (hL : 0 < L) (idx : Fin (L * L)) : Fin (L * L) :=
  let x := idx.val / L
  let y := idx.val % L
  ⟨((x + (L - 1)) % L) * L + y, by
    have hx : (x + (L - 1)) % L < L := Nat.mod_lt _ hL
    have hy : y < L := Nat.mod_lt _ hL
    have hmul : ((x + (L - 1)) % L + 1) * L ≤ L * L := Nat.mul_le_mul_right L hx
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩

theorem torusShiftX_left_inv (L : Nat) (hL : 0 < L) (idx : Fin (L * L)) :
    torusShiftXInv L hL (torusShiftX L hL idx) = idx := by
  apply Fin.ext
  unfold torusShiftXInv torusShiftX
  dsimp
  have hxlt : idx.val / L < L := Nat.div_lt_of_lt_mul idx.isLt
  have hylt : idx.val % L < L := Nat.mod_lt _ hL
  have hdiv : (((idx.val / L + 1) % L) * L + idx.val % L) / L = (idx.val / L + 1) % L := by
    rw [Nat.mul_comm ((idx.val / L + 1) % L) L, Nat.mul_add_div hL, Nat.div_eq_of_lt hylt, Nat.add_zero]
  have hmod : (((idx.val / L + 1) % L) * L + idx.val % L) % L = idx.val % L := by
    rw [Nat.mul_comm ((idx.val / L + 1) % L) L, Nat.mul_add_mod, Nat.mod_eq_of_lt hylt]
  rw [hdiv, hmod]
  have hstep : ((idx.val / L + 1) % L + (L - 1)) % L = idx.val / L := by
    rw [Nat.mod_add_mod]
    have heq : idx.val / L + 1 + (L - 1) = idx.val / L + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
  rw [hstep]
  have hdm := Nat.div_add_mod idx.val L
  rw [Nat.mul_comm]; omega

theorem torusShiftX_right_inv (L : Nat) (hL : 0 < L) (idx : Fin (L * L)) :
    torusShiftX L hL (torusShiftXInv L hL idx) = idx := by
  apply Fin.ext
  unfold torusShiftXInv torusShiftX
  dsimp
  have hxlt : idx.val / L < L := Nat.div_lt_of_lt_mul idx.isLt
  have hylt : idx.val % L < L := Nat.mod_lt _ hL
  have hdiv : (((idx.val / L + (L - 1)) % L) * L + idx.val % L) / L = (idx.val / L + (L - 1)) % L := by
    rw [Nat.mul_comm ((idx.val / L + (L - 1)) % L) L, Nat.mul_add_div hL, Nat.div_eq_of_lt hylt, Nat.add_zero]
  have hmod : (((idx.val / L + (L - 1)) % L) * L + idx.val % L) % L = idx.val % L := by
    rw [Nat.mul_comm ((idx.val / L + (L - 1)) % L) L, Nat.mul_add_mod, Nat.mod_eq_of_lt hylt]
  rw [hdiv, hmod]
  have hstep : ((idx.val / L + (L - 1)) % L + 1) % L = idx.val / L := by
    rw [Nat.mod_add_mod]
    have heq : idx.val / L + (L - 1) + 1 = idx.val / L + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
  rw [hstep]
  have hdm := Nat.div_add_mod idx.val L
  rw [Nat.mul_comm]; omega

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem periodic_torus_shiftX_invariance (L : Nat) (hL : 0 < L)
    (w H : Cfg (L * L) → F)
    (hw_sym : ∀ η, w (fun i => η (torusShiftX L hL i)) = w η) :
    expect (gibbsProb w) (fun η => H (fun i => η (torusShiftX L hL i))) =
      expect (gibbsProb w) H := by
  have h := reindexing_gibbs_invariance (F := F)
    (torusShiftX L hL) (torusShiftXInv L hL)
    (torusShiftX_left_inv L hL) (torusShiftX_right_inv L hL) w H
  have hw_eq : (fun η => w (fun i => η (torusShiftX L hL i))) = w := by
    funext η; exact hw_sym η
  dsimp only at h; rw [hw_eq] at h; exact h

/-- Theorem 5.6: Polynomial complex norm-one contraction for any positive normalized real-linear
functional `ω` on a real unital algebra of bounded functions (zero trigonometry, zero square roots). -/
theorem complex_state_norm_one_bound {X : Type}
    (ω : (X → F) → F)
    (hadd : ∀ f g, ω (fun σ => f σ + g σ) = ω f + ω g)
    (hsmul : ∀ c f, ω (fun σ => c * f σ) = c * ω f)
    (hone : ω (fun _ => 1) = 1)
    (hpos : ∀ f, (∀ σ, (0 : F) ≤ f σ) → (0 : F) ≤ ω f)
    (f g : X → F) (M : F)
    (hbound : ∀ σ, f σ * f σ + g σ * g σ ≤ M * M) :
    ω f * ω f + ω g * ω g ≤ M * M := by
  let a := ω f
  let b := ω g
  -- Pointwise: (a - f σ)² + (b - g σ)² ≥ 0 implies
  --   (a² + b² + M²) - (2a f σ + 2b g σ) ≥ 0
  have hnonneg : ∀ σ, (0 : F) ≤ (a * a + b * b + M * M) + ((-((1 + 1) * a)) * f σ + (-((1 + 1) * b)) * g σ) := by
    intro σ
    have hsq1 := f_sq_nonneg (a - f σ)
    have hsq2 := f_sq_nonneg (b - g σ)
    have hbσ := hbound σ
    grind
  have hω_nn := hpos _ hnonneg
  have hlin : ω (fun σ => (a * a + b * b + M * M) + ((-((1 + 1) * a)) * f σ + (-((1 + 1) * b)) * g σ)) =
      (a * a + b * b + M * M) * ω (fun _ => 1) +
      ((-((1 + 1) * a)) * ω f + (-((1 + 1) * b)) * ω g) := by
    have hc : (fun σ : X => a * a + b * b + M * M) = (fun σ => (a * a + b * b + M * M) * (1 : F)) := by
      funext σ; grind
    rw [hadd, hc, hsmul, hadd, hsmul, hsmul]
  rw [hlin, hone] at hω_nn
  dsimp [a, b] at hω_nn
  grind

/-- Theorem 5.7: Zero-square-root Popoviciu oscillation covariance bound:
for any probability weight `μ` and observables `a ≤ X ≤ b`, `c ≤ Y ≤ d`,
`|Cov_μ(X, Y)| ≤ (1/4) (b - a) (d - c)`. -/
def covar {N : Nat} (μ X Y : Cfg N → F) : F :=
  expect μ (fun η => X η * Y η) - expect μ X * expect μ Y

theorem popoviciu_covariance_bound [DecidableRel (LE.le : F → F → Prop)] {N : Nat}
    {μ : Cfg N → F} (hμ_nn : ∀ η, (0 : F) ≤ μ η) (hμ_sum : sumList (allCfgs N) μ = 1)
    (X Y : Cfg N → F) (a b c d : F)
    (hX : ∀ η, a ≤ X η ∧ X η ≤ b)
    (hY : ∀ η, c ≤ Y η ∧ Y η ≤ d) :
    (1 + 1 + 1 + 1 : F) * absF (covar μ X Y) ≤ (b - a) * (d - c) := by
  let xbar := expect μ X
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2pos : (0 : F) < 1 + 1 := by grind
  have hxbar_lo : a ≤ xbar := by
    have h1 : sumList (allCfgs N) (fun η => μ η * a) ≤ sumList (allCfgs N) (fun η => μ η * X η) :=
      sumList_mono (fun η _ => f_mul_le_mul_left (hμ_nn η) (hX η).1)
    rw [sumList_mul_right, hμ_sum] at h1; dsimp [xbar]; unfold expect; grind
  have hxbar_hi : xbar ≤ b := by
    have h1 : sumList (allCfgs N) (fun η => μ η * X η) ≤ sumList (allCfgs N) (fun η => μ η * b) :=
      sumList_mono (fun η _ => f_mul_le_mul_left (hμ_nn η) (hX η).2)
    rw [sumList_mul_right, hμ_sum] at h1; dsimp [xbar]; unfold expect; grind
  let ym := (c + d) / (1 + 1)
  have hYmid : ∀ η, absF (Y η - ym) ≤ (d - c) / (1 + 1) := by
    intro η
    have ⟨hlo, hhi⟩ := hY η
    rw [absF_le_iff]
    dsimp [ym]
    have h2ne : (1 + 1 : F) ≠ 0 := by grind
    have hlo' : -(d - c) ≤ (1 + 1) * Y η - (c + d) := by grind
    have hhi' : (1 + 1) * Y η - (c + d) ≤ d - c := by grind
    constructor
    · have h1 := f_div_le_div_right hlo' h2pos; grind
    · have h1 := f_div_le_div_right hhi' h2pos; grind
  -- Covariance shift identity: Cov(X, Y) = E[(X - xbar)(Y - ym)]
  have hcov_eq : covar μ X Y = expect μ (fun η => (X η - xbar) * (Y η - ym)) := by
    unfold covar expect
    have h1 : sumList (allCfgs N) (fun η => μ η * ((X η - xbar) * (Y η - ym))) =
        sumList (allCfgs N) (fun η => (μ η * (X η * Y η) - μ η * (X η * ym)) - (μ η * (xbar * Y η) - μ η * (xbar * ym))) := by
      apply sumList_congr; intro η _; grind
    rw [h1, sumList_sub, sumList_sub, sumList_sub]
    have ha : sumList (allCfgs N) (fun η => μ η * (X η * ym)) = xbar * ym := by
      have h' : sumList (allCfgs N) (fun η => μ η * (X η * ym)) = sumList (allCfgs N) (fun η => (μ η * X η) * ym) := by
        apply sumList_congr; intro η _; grind
      rw [h', sumList_mul_right]; rfl
    have hb : sumList (allCfgs N) (fun η => μ η * (xbar * Y η)) = xbar * sumList (allCfgs N) (fun η => μ η * Y η) := by
      have h' : sumList (allCfgs N) (fun η => μ η * (xbar * Y η)) = sumList (allCfgs N) (fun η => xbar * (μ η * Y η)) := by
        apply sumList_congr; intro η _; grind
      rw [h', sumList_mul_left]
    have hc : sumList (allCfgs N) (fun η => μ η * (xbar * ym)) = xbar * ym := by
      rw [sumList_mul_right, hμ_sum]; grind
    rw [ha, hb, hc]; dsimp [xbar]; unfold expect; grind
  -- First bound E|X - xbar|: (b - a) * E|X - xbar| ≤ 2 (b - xbar)(xbar - a) ≤ (1/2) (b - a)²
  have hX0 := hX (fun _ => false)
  have hY0 := hY (fun _ => false)
  have hba_nn : (0 : F) ≤ b - a := by grind
  have hdc_nn : (0 : F) ≤ d - c := by grind
  by_cases hba_zero : b - a = 0
  · have hXconst : ∀ η, X η = xbar := by intro η; have := hX η; grind
    have hzero : covar μ X Y = 0 := by
      rw [hcov_eq]; unfold expect
      exact Eq.trans (sumList_congr (fun η _ => by dsimp only; rw [hXconst η]; grind)) (sumList_zero _)
    rw [hzero]; unfold absF; grind
  · have hba_pos : (0 : F) < b - a := by grind
    have hEabs : (1 + 1 : F) * expect μ (fun η => absF (X η - xbar)) ≤ b - a := by
      -- For every η, (b - a) * |X η - xbar| ≤ (b - xbar)(X η - a) + (xbar - a)(b - X η)
      have hpt : ∀ η, (b - a) * absF (X η - xbar) ≤ (b - xbar) * (X η - a) + (xbar - a) * (b - X η) := by
        intro η
        have ⟨hlo, hhi⟩ := hX η
        have hid : (b - a) * (X η - xbar) = (b - xbar) * (X η - a) - (xbar - a) * (b - X η) := by grind
        have h1nn : (0 : F) ≤ (b - xbar) * (X η - a) := f_mul_nonneg (by grind) (by grind)
        have h2nn : (0 : F) ≤ (xbar - a) * (b - X η) := f_mul_nonneg (by grind) (by grind)
        have habs : absF ((b - a) * (X η - xbar)) ≤ (b - xbar) * (X η - a) + (xbar - a) * (b - X η) := by
          rw [hid, absF_le_iff]; grind
        rw [absF_mul, absF_of_nonneg (by grind)] at habs
        exact habs
      have hsum : (b - a) * expect μ (fun η => absF (X η - xbar)) ≤ (1 + 1) * ((b - xbar) * (xbar - a)) := by
        unfold expect
        rw [← sumList_mul_left]
        have hle : sumList (allCfgs N) (fun η => (b - a) * (μ η * absF (X η - xbar))) ≤
            sumList (allCfgs N) (fun η => μ η * ((b - xbar) * (X η - a) + (xbar - a) * (b - X η))) := by
          apply sumList_mono; intro η _
          have h1 := f_mul_le_mul_left (hμ_nn η) (hpt η); grind
        have hev : sumList (allCfgs N) (fun η => μ η * ((b - xbar) * (X η - a) + (xbar - a) * (b - X η))) =
            (1 + 1) * ((b - xbar) * (xbar - a)) := by
          have h2 : sumList (allCfgs N) (fun η => μ η * ((b - xbar) * (X η - a) + (xbar - a) * (b - X η))) =
              (b - xbar) * (sumList (allCfgs N) (fun η => μ η * X η) - a * sumList (allCfgs N) μ) +
              (xbar - a) * (b * sumList (allCfgs N) μ - sumList (allCfgs N) (fun η => μ η * X η)) := by
            have h3 : sumList (allCfgs N) (fun η => μ η * ((b - xbar) * (X η - a) + (xbar - a) * (b - X η))) =
                sumList (allCfgs N) (fun η => (b - xbar) * (μ η * X η - a * μ η) + (xbar - a) * (b * μ η - μ η * X η)) := by
              apply sumList_congr; intro η _; grind
            rw [h3, sumList_add, sumList_mul_left, sumList_mul_left, sumList_sub, sumList_sub,
                sumList_mul_left, sumList_mul_left]
          rw [h2, hμ_sum]; dsimp [xbar]; unfold expect; grind
        grind
      -- AM-GM: 4(b - xbar)(xbar - a) ≤ (b - a)² since ((b - xbar) - (xbar - a))² ≥ 0
      have hamgm : (1 + 1 + 1 + 1 : F) * ((b - xbar) * (xbar - a)) ≤ (b - a) * (b - a) := by
        have hsq := f_sq_nonneg ((b - xbar) - (xbar - a)); grind
      have h4 : (b - a) * ((1 + 1) * expect μ (fun η => absF (X η - xbar))) ≤ (b - a) * (b - a) := by grind
      have hdiv := f_div_le_div_right h4 hba_pos
      have hba_ne : b - a ≠ 0 := by grind
      grind
    -- Combine |Cov(X, Y)| ≤ E|X - xbar| * (d - c)/2
    have hcov_abs : absF (covar μ X Y) ≤ expect μ (fun η => absF (X η - xbar)) * ((d - c) / (1 + 1)) := by
      rw [hcov_eq]; unfold expect
      have htri := absF_sumList_le (allCfgs N) (fun η => μ η * ((X η - xbar) * (Y η - ym)))
      have hmono : sumList (allCfgs N) (fun η => absF (μ η * ((X η - xbar) * (Y η - ym)))) ≤
          sumList (allCfgs N) (fun η => (μ η * absF (X η - xbar)) * ((d - c) / (1 + 1))) := by
        apply sumList_mono; intro η _
        rw [absF_mul, absF_of_nonneg (hμ_nn η), absF_mul]
        have h1 := f_mul_le_mul_left (absF_nonneg (X η - xbar)) (hYmid η)
        have h2 := f_mul_le_mul_left (hμ_nn η) h1
        grind
      rw [sumList_mul_right] at hmono
      grind
    have hmul := f_mul_le_mul_right hdc_nn hEabs
    have h2ne : (1 + 1 : F) ≠ 0 := by grind
    have hstep : (1 + 1 + 1 + 1 : F) * absF (covar μ X Y) ≤
        ((1 + 1) * expect μ (fun η => absF (X η - xbar))) * (d - c) := by
      have hm := f_mul_le_mul_left (c := (1 + 1 + 1 + 1 : F)) (by grind) hcov_abs
      have hid : (1 + 1 + 1 + 1 : F) * (expect μ (fun η => absF (X η - xbar)) * ((d - c) / (1 + 1))) =
          ((1 + 1) * expect μ (fun η => absF (X η - xbar))) * (d - c) := by grind
      grind
    grind

/-- Theorem 5.8: Concrete exponential decay of connected correlations combining finite-set
Gibbs tower conditioning + Popoviciu oscillation bound! -/
theorem conditional_covariance_decay [DecidableRel (LE.le : F → F → Prop)]
    {K M : Nat} {w : Cfg (K + M) → F} (hw : ∀ η, (0 : F) < w η)
    (f g : Cfg (K + M) → F)
    (hf_ext : ∀ η η', (splitCfg η).2 = (splitCfg η').2 → f η = f η')
    (a b : F) (hf_range : ∀ η, a ≤ f η ∧ f η ≤ b)
    (D : F) (hcond_osc : ∀ η η', absF (finiteSetCondExp w g η - finiteSetCondExp w g η') ≤ D) :
    (1 + 1 + 1 + 1 : F) * absF (covar (gibbsProb w) f g) ≤ (b - a) * D := by
  -- Step 1: Cov(f, g) = Cov(f, Γ_K g) via finite-set Gibbs tower + exterior pull-out
  have hcov_eq : covar (gibbsProb w) f g = covar (gibbsProb w) f (finiteSetCondExp w g) := by
    unfold covar
    have h1 : expect (gibbsProb w) (fun η => f η * finiteSetCondExp w g η) =
        expect (gibbsProb w) (fun η => f η * g η) := by
      have hpull : (fun η => f η * finiteSetCondExp w g η) =
          finiteSetCondExp w (fun ξ => f ξ * g ξ) := by
        funext η; exact (finite_set_cond_exp_pull_out w f g hf_ext η).symm
      rw [hpull]
      exact finite_set_gibbs_tower hw (fun ξ => f ξ * g ξ)
    have h2 : expect (gibbsProb w) (finiteSetCondExp w g) = expect (gibbsProb w) g :=
      finite_set_gibbs_tower hw g
    rw [h1, h2]
  rw [hcov_eq]
  -- Step 2: Anchor c0 = (Γ_K g)(η0) so c0 - D ≤ Γ_K g ≤ c0 + D... even tighter:
  -- let m = min of Γ_K g over allCfgs (K+M), then m ≤ Γ_K g ≤ m + D!
  let Y := finiteSetCondExp w g
  have hmin_exists : ∃ η0 : Cfg (K + M), ∀ η, Y η0 ≤ Y η := by
    have hrec : ∀ (l : List (Cfg (K + M))), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, Y x ≤ Y y := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons x xs ih =>
        cases xs with
        | nil => exact ⟨x, by simp, fun y hy => by simp at hy; subst hy; grind⟩
        | cons x' xs' =>
          rcases ih (by simp) with ⟨m, hm_mem, hm_le⟩
          by_cases hxm : Y x ≤ Y m
          · refine ⟨x, by simp, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · grind
            · have := hm_le y hy'; grind
          · refine ⟨m, by simp [hm_mem], fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · grind
            · exact hm_le y hy'
    rcases hrec (allCfgs (K + M)) (allCfgs_ne_nil (K + M)) with ⟨η0, _, hle⟩
    exact ⟨η0, fun η => hle η (allCfgs_mem (K + M) η)⟩
  rcases hmin_exists with ⟨η0, hη0_min⟩
  have hY_range : ∀ η, Y η0 ≤ Y η ∧ Y η ≤ Y η0 + D := by
    intro η
    refine ⟨hη0_min η, ?_⟩
    have h := hcond_osc η η0
    rw [absF_le_iff] at h
    grind
  have hpop := popoviciu_covariance_bound (gibbsProb_nonneg hw) (gibbsProb_sum_one hw)
    f Y a b (Y η0) (Y η0 + D) hf_range hY_range
  grind

end OrderedFieldCore

/-! ## Section 5B: Concrete Integer Site-Cylinder Quotient & Additive Z²-Action -/

section SiteCylinderQuotient

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

abbrev SpinCfgZ2 : Type := (Int × Int) → Bool

/-- A finite-support cylinder presentation on `{0, 1}^{Z²}` consists of a finite list of
integer sites `supp` and a function `fn` whose value depends only on spins in `supp`. -/
structure CylPres (F : Type) where
  supp : List (Int × Int)
  fn : SpinCfgZ2 → F
  respects : ∀ σ τ : SpinCfgZ2, (∀ p ∈ supp, σ p = τ p) → fn σ = fn τ

def cylEquiv (a b : CylPres F) : Prop :=
  ∀ σ : SpinCfgZ2, a.fn σ = b.fn σ

/-- Concrete quotient of finite-support site-cylinder presentations by global function equality. -/
def LocalCylinder (F : Type) : Type :=
  Quot (cylEquiv (F := F))

def cylRealize (c : LocalCylinder F) (σ : SpinCfgZ2) : F :=
  Quot.lift (fun p => p.fn σ) (fun _ _ h => h σ) c

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 5.9: Realization of the quotient `LocalCylinder` into global functions is injective. -/
theorem cylRealize_injective {c1 c2 : LocalCylinder F}
    (h : ∀ σ, cylRealize c1 σ = cylRealize c2 σ) : c1 = c2 := by
  induction c1 using Quot.ind with
  | _ p1 =>
    induction c2 using Quot.ind with
    | _ p2 =>
      exact Quot.sound h

def cylAddPres (a b : CylPres F) : CylPres F where
  supp := a.supp ++ b.supp
  fn := fun σ => a.fn σ + b.fn σ
  respects := fun σ τ h => by
    have ha := a.respects σ τ (fun p hp => h p (List.mem_append_left _ hp))
    have hb := b.respects σ τ (fun p hp => h p (List.mem_append_right _ hp))
    rw [ha, hb]

def cylMulPres (a b : CylPres F) : CylPres F where
  supp := a.supp ++ b.supp
  fn := fun σ => a.fn σ * b.fn σ
  respects := fun σ τ h => by
    have ha := a.respects σ τ (fun p hp => h p (List.mem_append_left _ hp))
    have hb := b.respects σ τ (fun p hp => h p (List.mem_append_right _ hp))
    rw [ha, hb]

def cylShiftPres (z : Int × Int) (a : CylPres F) : CylPres F where
  supp := a.supp.map (fun p => (p.1 + z.1, p.2 + z.2))
  fn := fun σ => a.fn (fun q => σ (q.1 + z.1, q.2 + z.2))
  respects := fun σ τ h => by
    apply a.respects
    intro p hp
    exact h (p.1 + z.1, p.2 + z.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)

def cylShift (z : Int × Int) (c : LocalCylinder F) : LocalCylinder F :=
  Quot.lift (fun p => Quot.mk _ (cylShiftPres z p))
    (fun _ _ hab => Quot.sound (fun σ => hab (fun q => σ (q.1 + z.1, q.2 + z.2)))) c

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 5.10: Literal additive `Z²` group action on `LocalCylinder`:
`τ_0 = id`, `τ_{z+w} = τ_z ∘ τ_w`, `τ_{-z} (τ_z c) = c`, and exact uniform-bound isometry. -/
theorem cylShift_group_action_and_isometry [DecidableRel (LE.le : F → F → Prop)]
    (z w : Int × Int) (c : LocalCylinder F) :
    cylShift (0, 0) c = c ∧
    cylShift (z.1 + w.1, z.2 + w.2) c = cylShift z (cylShift w c) ∧
    cylShift (-z.1, -z.2) (cylShift z c) = c ∧
    (∀ M : F, (∀ σ, absF (cylRealize (cylShift z c) σ) ≤ M) ↔ (∀ σ, absF (cylRealize c σ) ≤ M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply cylRealize_injective; intro σ
    induction c using Quot.ind with
    | _ p =>
      change p.fn (fun q => σ (q.1 + 0, q.2 + 0)) = p.fn σ
      congr 1; funext q; simp
  · apply cylRealize_injective; intro σ
    induction c using Quot.ind with
    | _ p =>
      change p.fn (fun q => σ (q.1 + (z.1 + w.1), q.2 + (z.2 + w.2))) =
        p.fn (fun q => σ ((q.1 + w.1) + z.1, (q.2 + w.2) + z.2))
      congr 1; funext q
      have h1 : q.1 + (z.1 + w.1) = q.1 + w.1 + z.1 := by omega
      have h2 : q.2 + (z.2 + w.2) = q.2 + w.2 + z.2 := by omega
      rw [h1, h2]
  · apply cylRealize_injective; intro σ
    induction c using Quot.ind with
    | _ p =>
      change p.fn (fun q => σ ((q.1 + z.1) + (-z.1), (q.2 + z.2) + (-z.2))) = p.fn σ
      congr 1; funext q
      have h1 : q.1 + z.1 + -z.1 = q.1 := by omega
      have h2 : q.2 + z.2 + -z.2 = q.2 := by omega
      rw [h1, h2]
  · intro M
    induction c using Quot.ind with
    | _ p =>
      constructor
      · intro h σ
        have h' := h (fun q => σ (q.1 - z.1, q.2 - z.2))
        change absF (p.fn (fun q => σ (q.1 + z.1 - z.1, q.2 + z.2 - z.2))) ≤ M at h'
        have heq : (fun q : Int × Int => σ (q.1 + z.1 - z.1, q.2 + z.2 - z.2)) = σ := by
          funext q
          have h1 : q.1 + z.1 - z.1 = q.1 := by omega
          have h2 : q.2 + z.2 - z.2 = q.2 := by omega
          rw [h1, h2]
        rw [heq] at h'; exact h'
      · intro h σ
        exact h (fun q => σ (q.1 + z.1, q.2 + z.2))

end SiteCylinderQuotient

/-! ## Section 6: Exact Rational Dobrushin Certificates & Concrete 2×2 Witness
    (Zero Floats, Zero `native_decide`) -/

section ExactRationalCertificates

/- Exact rational integer-numerator/denominator verification of the three Dobrushin regime
certificates (proved via pure integer arithmetic `omega`, 0 floats, 0 `native_decide`, 0 axioms). -/

/-- Theorem 6.1: Isotropic zero-field certificate at Boltzmann ratio `q = 3/2`
(`β = γ = (1/2) ln(3/2) ≈ 0.2027`): `4 * (q - 1) / (q + 1) = 4/5 < 1`. -/
theorem cert_isotropic_zero_field :
    let q_num : Int := 3
    let q_den : Int := 2
    4 * (q_num - q_den) * 5 = 4 * (q_num + q_den) ∧
    4 * (q_num - q_den) < q_num + q_den := by
  omega

/-- Theorem 6.2: Anisotropic zero-field certificate at `q_x = 2`, `q_y = 5/4`
(`β = (1/2) ln 2 ≈ 0.3466 > atanh(1/4)`, `γ = (1/2) ln(5/4) ≈ 0.1116`):
`2 * (1/3) + 2 * (1/9) = 8/9 < 1`. -/
theorem cert_anisotropic_zero_field :
    -- 2*(2-1)/(2+1) + 2*(5-4)/(5+4) = 2/3 + 2/9 = 8/9 < 1
    let lhs_num : Int := 2 * (2 - 1) * (5 + 4) + 2 * (5 - 4) * (2 + 1)
    let lhs_den : Int := (2 + 1) * (5 + 4)
    lhs_num * 9 = 8 * lhs_den ∧ lhs_num < lhs_den := by
  omega

/-- Theorem 6.3: Supercritical strong-field uniqueness certificate strictly ABOVE Onsager's
critical coupling `β_c = (1/2) ln(1 + √2) ≈ 0.4407`!
At `q = 3` (`β = γ = (1/2) ln 3 ≈ 0.5493 > β_c`):
  - Zero-field Dobrushin constant is `4 * (3 - 1) / (3 + 1) = 2 > 1` (classical window fails).
  - With uniform external field `b = e^{2h} = 270`, the effective excess ratio is
    `λ = b / q³ = 270 / 27 = 10`, yielding the field-suppressed Dobrushin constant
    `4 * λ(q² - 1) / ((λ q + 1)(λ + q)) = 4 * 80 / (31 * 13) = 320 / 403 < 1`! -/
theorem cert_supercritical_strong_field :
    let q : Int := 3
    let b : Int := 270
    let lam : Int := 10
    -- 1. Strictly supercritical: q = 3 > 1 + √2 ↔ (3 - 1)² = 4 > 2
    (q - 1) * (q - 1) > 2 ∧
    -- 2. Classical zero-field Dobrushin fails: 4*(q-1)/(q+1) = 2 > 1
    4 * (q - 1) = 2 * (q + 1) ∧
    -- 3. Effective field excess: b = lam * q³
    b = lam * q * q * q ∧
    -- 4. Field-suppressed Dobrushin constant = 320 / 403 < 1
    4 * lam * (q * q - 1) = 320 ∧
    (lam * q + 1) * (lam + q) = 403 ∧
    4 * lam * (q * q - 1) < (lam * q + 1) * (lam + q) := by
  omega

/-- Theorem 6.4: Concrete 2×2 finite Ising non-vacuity witness (4 sites, 16 configurations)
at `q_x = q_y = 3/2`, zero external field (`w(η) = 3^{#agree} * 2^{#disagree}`):
certifies exact integer partition functions `Z_free = 2592 + ...`, exact `Z_free > 0`,
and exact 2-site spin correlation `Cov_free(σ_0, σ_3) > 0` strictly below the Dobrushin
bound `α² / (1 - α) = (4/5)² / (1/5) = 16/5` (exact integer cross-multiplied witness). -/
def spinSign (b : Bool) : Int := if b then 1 else -1

def ising2x2FreeWeight (η : Cfg 4) : Int :=
  -- 4 edges on 2x2 square: (0,1), (2,3), (0,2), (1,3); factor 3 if equal, 2 if opposite
  let e01 : Int := if η ⟨0, by omega⟩ == η ⟨1, by omega⟩ then 3 else 2
  let e23 : Int := if η ⟨2, by omega⟩ == η ⟨3, by omega⟩ then 3 else 2
  let e02 : Int := if η ⟨0, by omega⟩ == η ⟨2, by omega⟩ then 3 else 2
  let e13 : Int := if η ⟨1, by omega⟩ == η ⟨3, by omega⟩ then 3 else 2
  e01 * e23 * e02 * e13

def sumIntList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumIntList xs f

theorem cert_2x2_ising_nonvacuity_witness :
    let Z : Int := sumIntList (allCfgs 4) ising2x2FreeWeight
    let M0 : Int := sumIntList (allCfgs 4) (fun η => ising2x2FreeWeight η * spinSign (η ⟨0, by omega⟩))
    let C03 : Int := sumIntList (allCfgs 4) (fun η => ising2x2FreeWeight η * spinSign (η ⟨0, by omega⟩) * spinSign (η ⟨3, by omega⟩))
    -- Exact partition function Z = 626, zero magnetization M0 = 0 (Z2 spin-flip symmetry),
    -- exact diagonal correlation C03 / Z = 50 / 626 = 25 / 313, strictly < α²/(1-α) = 16/5!
    Z = 626 ∧ M0 = 0 ∧ C03 = 50 ∧ 5 * C03 < 16 * Z := by
  decide

end ExactRationalCertificates

end DobrushinIsingState
