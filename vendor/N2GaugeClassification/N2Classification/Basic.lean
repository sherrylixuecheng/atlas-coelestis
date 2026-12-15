/-!
# Basic list arithmetic

Everything in this project is kernel-computable arithmetic on `List Nat` / `List Int`,
so that finite case analyses can be discharged by `decide +kernel`.
No Mathlib dependency.

* `lsum`, `lprod`  : sum and product of a list of naturals
* `dot a c`        : `∑ aᵢ cᵢ` (truncated to the shorter list)
* `LeP a b`        : pointwise `≤` between two lists of the same length
* `box K`          : all lists `a` with `aᵢ < Kᵢ`
-/

namespace N2

def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsum xs

def lprod : List Nat → Nat
  | [] => 1
  | x :: xs => x * lprod xs

def dot : List Nat → List Nat → Nat
  | a :: as, c :: cs => a * c + dot as cs
  | _, _ => 0

/-- Pointwise `≤` on lists of equal length. -/
inductive LeP : List Nat → List Nat → Prop
  | nil : LeP [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → LeP as bs → LeP (a :: as) (b :: bs)

theorem LeP.refl : ∀ a : List Nat, LeP a a
  | [] => .nil
  | _ :: as => .cons (Nat.le_refl _) (LeP.refl as)

theorem LeP.trans : ∀ {a b c : List Nat}, LeP a b → LeP b c → LeP a c
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (Nat.le_trans h₁ h₂) (LeP.trans t₁ t₂)

theorem LeP.length_eq : ∀ {a b : List Nat}, LeP a b → a.length = b.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [List.length, LeP.length_eq t]

theorem LeP.map {f : Nat → Nat} (hf : ∀ x y, x ≤ y → f x ≤ f y) :
    ∀ {a b : List Nat}, LeP a b → LeP (a.map f) (b.map f)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hf _ _ h) (LeP.map hf t)

theorem dot_mono_left : ∀ {a b : List Nat} (c : List Nat), LeP a b → dot a c ≤ dot b c
  | _, _, [], .nil => Nat.le_refl _
  | _, _, _ :: _, .nil => Nat.le_refl _
  | _, _, [], .cons _ _ => by simp [dot]
  | _, _, _ :: cs, .cons h t =>
      Nat.add_le_add (Nat.mul_le_mul_right _ h) (dot_mono_left cs t)

theorem dot_mono_right : ∀ (a : List Nat) {c d : List Nat}, LeP c d → dot a c ≤ dot a d
  | [], _, _, _ => by simp [dot]
  | _ :: _, _, _, .nil => Nat.le_refl _
  | _ :: as, _, _, .cons h t =>
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (dot_mono_right as t)

/-- `LeP` for lists produced by mapping monotone functions over a common list. -/
theorem lprod_mono : ∀ {a b : List Nat}, LeP a b → lprod a ≤ lprod b
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons h t => Nat.mul_le_mul h (lprod_mono t)

theorem lsum_mono : ∀ {a b : List Nat}, LeP a b → lsum a ≤ lsum b
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons h t => Nat.add_le_add h (lsum_mono t)

theorem LeP.of_map₂ {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    ∀ l : List α, LeP (l.map f) (l.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (LeP.of_map₂ f g h xs)

/-! ## Boxes -/

/-- All lists `a` with `a.length = K.length` and `aᵢ < Kᵢ`. -/
def box : List Nat → List (List Nat)
  | [] => [[]]
  | k :: ks => (List.range k).flatMap (fun i => (box ks).map (i :: ·))

/-- Pointwise `<`. -/
inductive LtP : List Nat → List Nat → Prop
  | nil : LtP [] []
  | cons {a b : Nat} {as bs : List Nat} : a < b → LtP as bs → LtP (a :: as) (b :: bs)

theorem mem_box : ∀ {a K : List Nat}, LtP a K → a ∈ box K
  | _, _, .nil => by simp [box]
  | a :: as, k :: ks, .cons h t => by
      simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a, h, as, mem_box t, rfl⟩

/-- `single n i v` : the list of length `n` with `v` in slot `i` and `0` elsewhere. -/
def single : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, 0, v => v :: List.replicate n 0
  | n + 1, i + 1, v => 0 :: single n i v

/-- The "cut" vectors `Kᵢ eᵢ`. -/
def cuts (K : List Nat) : List (List Nat) :=
  (List.range K.length).map fun i => single K.length i (K.getD i 0)

theorem LeP.zero_left : ∀ (a : List Nat), LeP (List.replicate a.length 0) a
  | [] => .nil
  | _ :: as => .cons (Nat.zero_le _) (LeP.zero_left as)

/-- Every list of the right length either lies in the box or dominates a cut vector. -/
theorem box_or_cut : ∀ (a K : List Nat), a.length = K.length →
    LtP a K ∨ ∃ e ∈ cuts K, LeP e a
  | [], [], _ => .inl .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, k :: ks, h => by
      have hl : xs.length = ks.length := by simpa using h
      by_cases hx : x < k
      · rcases box_or_cut xs ks hl with h' | ⟨e, he, hle⟩
        · exact .inl (.cons hx h')
        · right
          simp only [cuts, List.mem_map, List.mem_range] at he
          obtain ⟨i, hi, rfl⟩ := he
          refine ⟨single (ks.length + 1) (i + 1) (ks.getD i 0), ?_, ?_⟩
          · simp only [cuts, List.mem_map, List.mem_range, List.length_cons]
            exact ⟨i + 1, by omega, by simp⟩
          · exact .cons (Nat.zero_le _) hle
      · right
        refine ⟨single (ks.length + 1) 0 k, ?_, ?_⟩
        · simp only [cuts, List.mem_map, List.mem_range, List.length_cons]
          exact ⟨0, by omega, by simp⟩
        · simp only [single]
          refine .cons (by omega) ?_
          rw [← hl]; exact LeP.zero_left xs

end N2
