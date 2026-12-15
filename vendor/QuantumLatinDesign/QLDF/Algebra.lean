module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Star-Ring and Star-Field Foundations (`QLDF.Algebra`)

Zero-Mathlib algebraic foundations for exact quantum combinatorial designs over
arbitrary commutative star-fields `K` (capturing `ℚ`, `ℝ`, `ℂ`, quadratic fields
`ℚ(√d)`, and cyclotomic towers simultaneously), together with finite sums over
`Fin n` and concrete `StarField` instances (`RatK = ℚ` and quadratic extensions
`QuadK`) used in non-vacuity proofs.
-/

namespace QLDF.Algebra

@[expose] public section

/-- A commutative ring with an involutive conjugation `star`, extending Lean's native
    notation classes so `+`, `*`, `-`, `0`, `1` unify syntactically everywhere. -/
class StarRing (K : Type) extends Zero K, One K, Add K, Neg K, Mul K where
  star : K → K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg : ∀ a : K, a + (-a) = 0
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  star_zero : star 0 = 0
  star_one : star 1 = 1
  star_add : ∀ a b : K, star (a + b) = star a + star b
  star_mul : ∀ a b : K, star (a * b) = star a * star b
  star_star : ∀ a : K, star (star a) = a

/-- A commutative field with an involutive conjugation `star`. -/
class StarField (K : Type) extends StarRing K where
  inv : K → K
  one_ne_zero : (1 : K) ≠ 0
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0
  star_inv : ∀ a : K, StarRing.star (inv a) = inv (StarRing.star a)

instance {K : Type} [StarRing K] : Sub K := ⟨fun a b => a + (-b)⟩
instance {K : Type} [StarField K] : Div K := ⟨fun a b => a * StarField.inv b⟩

/-- Embed a natural number into a `StarRing`. -/
def ofNatK {K : Type} [StarRing K] : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

/-- Embed an integer into a `StarRing`. -/
def ofIntK {K : Type} [StarRing K] : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

/-- Natural power in a `StarRing` (`0^0 = 1`). -/
def npowK {K : Type} [StarRing K] (a : K) : Nat → K
  | 0 => 1
  | n + 1 => a * npowK a n

/-- Integer power in a `StarField`. -/
def zpowK {K : Type} [StarField K] (a : K) : Int → K
  | Int.ofNat n => npowK a n
  | Int.negSucc n => StarField.inv (npowK a (n + 1))

section BasicLemmas

variable {K : Type} [StarRing K]

theorem add_zero_k (a : K) : a + 0 = a := by
  rw [StarRing.add_comm, StarRing.zero_add]

theorem neg_add_k (a : K) : -a + a = 0 := by
  rw [StarRing.add_comm, StarRing.add_neg]

theorem mul_one_k (a : K) : a * 1 = a := by
  rw [StarRing.mul_comm, StarRing.one_mul]

theorem right_distrib_k (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [StarRing.mul_comm, StarRing.left_distrib, StarRing.mul_comm c a, StarRing.mul_comm c b]

theorem add_left_cancel_k {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← StarRing.add_assoc, ← StarRing.add_assoc, neg_add_k, StarRing.zero_add, StarRing.zero_add] at h1
  exact h1

theorem mul_zero_k (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← StarRing.left_distrib, StarRing.zero_add, add_zero_k]
  exact add_left_cancel_k h

theorem zero_mul_k (a : K) : 0 * a = 0 := by
  rw [StarRing.mul_comm]
  exact mul_zero_k a

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply add_left_cancel_k (a := a)
  rw [h, StarRing.add_neg]

theorem neg_zero_k : -(0 : K) = 0 :=
  (neg_eq_of_add_eq_zero (StarRing.zero_add 0)).symm

theorem neg_neg_k (a : K) : -(-a) = a :=
  (neg_eq_of_add_eq_zero (neg_add_k a)).symm

theorem mul_neg_k (a b : K) : a * (-b) = -(a * b) := by
  apply neg_eq_of_add_eq_zero
  rw [← StarRing.left_distrib, StarRing.add_neg, mul_zero_k]

theorem neg_mul_k (a b : K) : (-a) * b = -(a * b) := by
  rw [StarRing.mul_comm, StarRing.mul_comm a b]
  exact mul_neg_k b a

theorem neg_add_distrib_k (a b : K) : -(a + b) = -a + -b := by
  apply (neg_eq_of_add_eq_zero _).symm
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [StarRing.add_assoc, ← StarRing.add_assoc b (-a) (-b),
              StarRing.add_comm b (-a), StarRing.add_assoc (-a) b (-b),
              ← StarRing.add_assoc]
    _ = 0 + 0 := by rw [StarRing.add_neg, StarRing.add_neg]
    _ = 0 := StarRing.zero_add 0

theorem star_neg_k (a : K) : StarRing.star (-a) = -(StarRing.star a) := by
  apply neg_eq_of_add_eq_zero
  rw [← StarRing.star_add, StarRing.add_neg, StarRing.star_zero]

theorem star_ofNatK (n : Nat) : StarRing.star (ofNatK (K := K) n) = ofNatK n := by
  induction n with
  | zero => exact StarRing.star_zero
  | succ k ih =>
    simp only [ofNatK]
    rw [StarRing.star_add, ih, StarRing.star_one]

theorem star_ofIntK (z : Int) : StarRing.star (ofIntK (K := K) z) = ofIntK z := by
  cases z with
  | ofNat n => exact star_ofNatK n
  | negSucc n =>
    simp only [ofIntK]
    rw [star_neg_k, star_ofNatK]

theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl

theorem sub_self_k (a : K) : a - a = 0 := StarRing.add_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : (a + (-b)) + b = 0 + b := congrArg (· + b) h
  rw [StarRing.add_assoc, neg_add_k, add_zero_k, StarRing.zero_add] at h1
  exact h1

theorem mul_four_swap (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [StarRing.mul_assoc, ← StarRing.mul_assoc b c d, StarRing.mul_comm b c,
      StarRing.mul_assoc c b d, ← StarRing.mul_assoc]

theorem add_four_swap (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [StarRing.add_assoc, ← StarRing.add_assoc b c d, StarRing.add_comm b c,
      StarRing.add_assoc c b d, ← StarRing.add_assoc]

end BasicLemmas

section FieldLemmas

variable {K : Type} [StarField K]

theorem inv_mul_k {a : K} (ha : a ≠ 0) : StarField.inv a * a = 1 := by
  rw [StarRing.mul_comm]
  exact StarField.mul_inv a ha

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : StarField.inv a * (a * b) = StarField.inv a * 0 := congrArg (StarField.inv a * ·) h
      rw [mul_zero_k, ← StarRing.mul_assoc, inv_mul_k ha, StarRing.one_mul] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha]; exact zero_mul_k b
    | inr hb => rw [hb]; exact mul_zero_k a

theorem mul_ne_zero_k {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero_k {a : K} (ha : a ≠ 0) : StarField.inv a ≠ 0 := by
  intro h
  have h1 := StarField.mul_inv a ha
  rw [h, mul_zero_k] at h1
  exact StarField.one_ne_zero h1.symm

theorem star_ne_zero_k {a : K} (ha : a ≠ 0) : StarRing.star a ≠ 0 := by
  intro h
  have h1 := congrArg StarRing.star h
  rw [StarRing.star_star, StarRing.star_zero] at h1
  exact ha h1

theorem mul_left_cancel_k {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : StarField.inv a * (a * b) = StarField.inv a * (a * c) :=
    congrArg (StarField.inv a * ·) h
  rw [← StarRing.mul_assoc, ← StarRing.mul_assoc, inv_mul_k ha, StarRing.one_mul, StarRing.one_mul] at h1
  exact h1

end FieldLemmas

/-! ### Finite Sums over `Fin n` -/

/-- Sum `f 0 + f 1 + ... + f (n - 1)` in a `StarRing K`. -/
def finSum {K : Type} [StarRing K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

section FinSumLemmas

variable {K : Type} [StarRing K]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, StarRing.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    simp only [finSum, StarRing.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact add_four_swap _ _ _ _

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (mul_zero_k c).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, StarRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (zero_mul_k c).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, right_distrib_k]

theorem star_finSum {n : Nat} (f : Fin n → K) :
    StarRing.star (finSum n f) = finSum n (fun i => StarRing.star (f i)) := by
  induction n with
  | zero => exact StarRing.star_zero
  | succ k ih =>
    simp only [finSum]
    rw [StarRing.star_add, ih]

theorem finSum_single {n : Nat} (j : Fin n) (v : K) :
    finSum n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases h : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
      subst hj
      have hprev : finSum k (fun i : Fin k => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero k
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have hv : i.val = k := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt hv
          simp [hne]
      rw [hprev]
      simp [StarRing.zero_add]
    · have hjlt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq; exact h (congrArg Fin.val heq).symm
      simp only [hlast, ↓reduceIte, add_zero_k]
      rw [finSum_congr (g := fun i : Fin k => if i = j' then v else 0)]
      · exact ih j'
      · intro i
        by_cases hi : i = j'
        · subst hi
          have heq : (⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩ : Fin (k + 1)) = j := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
            intro heq; apply hi; apply Fin.ext; exact congrArg (fun x : Fin (k + 1) => x.val) heq
          simp only [hi, hne, ↓reduceIte]

/-- Transport `finSum` across an equality of lengths. -/
theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → K) :
    finSum a f = finSum b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Split a sum over `Fin (a + b)` into `Fin a` and `Fin b`. -/
theorem finSum_split {a b : Nat} (f : Fin (a + b) → K) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    rw [finSum_cast (Nat.add_zero a) f]
    simp only [finSum, add_zero_k]
  | succ m ih =>
    have hstep : a + (m + 1) = (a + m) + 1 := (Nat.add_assoc a m 1).symm
    rw [finSum_cast hstep f]
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact StarRing.add_assoc _ _ _

/-- Double sum swap: `∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j`. -/
theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

/-- Product-index sum over `Fin (m * n)` decomposes into nested sums over `Fin m` and `Fin n`. -/
theorem finSum_prod {m n : Nat} (f : Fin (m * n) → K) :
    finSum (m * n) f =
      finSum m (fun i => finSum n (fun j =>
        f ⟨i.val * n + j.val, by
          have hi : i.val + 1 ≤ m := i.isLt
          have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
          have h2 : i.val * n + n = (i.val + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]
          omega⟩)) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n) f]
    rfl
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [finSum_cast hmul f, finSum_split, ih]
    simp only [finSum]

end FinSumLemmas

/-! ### Exact Rational Field `RatK = ℚ` via Quotient (Zero-Mathlib Concrete `StarField`) -/

/-- Pre-rational fraction `num / den` with `den ≠ 0`. -/
structure PreRat where
  num : Int
  den : Int
  den_ne : den ≠ 0

def preRatEquiv (a b : PreRat) : Prop := a.num * b.den = b.num * a.den

theorem preRatEquiv_refl (a : PreRat) : preRatEquiv a a := rfl

theorem preRatEquiv_symm {a b : PreRat} (h : preRatEquiv a b) : preRatEquiv b a := h.symm

theorem preRatEquiv_trans {a b c : PreRat} (h1 : preRatEquiv a b) (h2 : preRatEquiv b c) :
    preRatEquiv a c := by
  apply Int.eq_of_mul_eq_mul_right b.den_ne
  unfold preRatEquiv at h1 h2
  grind

instance preRatSetoid : Setoid PreRat where
  r := preRatEquiv
  iseqv := ⟨preRatEquiv_refl, preRatEquiv_symm, preRatEquiv_trans⟩

/-- Exact field `ℚ` constructed as a quotient of `PreRat` (zero Mathlib, clean `Quot.sound`). -/
abbrev RatK := Quotient preRatSetoid

namespace RatK

def mk (n d : Int) (hd : d ≠ 0) : RatK := Quotient.mk preRatSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatK := mk n 1 (by decide)

def zero : RatK := ofInt 0
def one  : RatK := ofInt 1

def add : RatK → RatK → RatK :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      grind)

def neg : RatK → RatK :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.den_ne)
    (fun a₁ a₂ ha => by
      apply Quotient.sound
      change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      grind)

def mul : RatK → RatK → RatK :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      grind)

def inv : RatK → RatK :=
  Quotient.lift
    (fun a => if h : a.num = 0 then zero else mk a.den a.num h)
    (fun a₁ a₂ ha => by
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      by_cases h1 : a₁.num = 0
      · have h2 : a₂.num = 0 := by
          rw [h1, Int.zero_mul] at ha
          exact (Int.mul_eq_zero.mp ha.symm).resolve_right a₁.den_ne
        simp [h1, h2]
      · have h2 : a₂.num ≠ 0 := by
          intro hz; rw [hz, Int.zero_mul] at ha
          exact h1 ((Int.mul_eq_zero.mp ha).resolve_right a₂.den_ne)
        simp only [h1, h2, ↓reduceDIte]
        apply Quotient.sound
        change a₁.den * a₂.num = a₂.den * a₁.num
        grind)

instance : Zero RatK := ⟨zero⟩
instance : One RatK := ⟨one⟩
instance : Add RatK := ⟨add⟩
instance : Neg RatK := ⟨neg⟩
instance : Mul RatK := ⟨mul⟩

instance : StarRing RatK where
  star := id
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    grind
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    grind
  zero_add a := by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    grind
  add_neg a := by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
    grind
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    grind
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply Quotient.sound
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    grind
  one_mul a := by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change (1 * x.num) * x.den = x.num * (1 * x.den)
    grind
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
           ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    grind
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl

instance : StarField RatK where
  inv := inv
  one_ne_zero := by
    intro h
    have heq := Quotient.exact h
    change (1 : Int) * 1 = 0 * 1 at heq
    omega
  mul_inv a ha := by
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnz : x.num ≠ 0 := by
      intro hz; apply hx; apply Quotient.sound
      change x.num * 1 = 0 * x.den; omega
    change mul (Quotient.mk preRatSetoid x) (if h : x.num = 0 then zero else mk x.den x.num h) = one
    simp only [hnz, ↓reduceDIte]
    apply Quotient.sound
    change (x.num * x.den) * 1 = 1 * (x.den * x.num)
    grind
  inv_zero := by
    change (if h : (0 : Int) = 0 then zero else mk 1 0 h) = zero
    simp
  star_inv _ := rfl

theorem ofNatK_eq (n : Nat) : ofNatK (K := RatK) n = ofInt n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [ofNatK, ih]
    apply Quotient.sound
    change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * (1 * 1)
    omega

theorem ofNatK_ne_zero {n : Nat} (hn : n ≠ 0) : ofNatK (K := RatK) n ≠ 0 := by
  rw [ofNatK_eq]
  intro h
  have heq := Quotient.exact h
  change (n : Int) * 1 = 0 * 1 at heq
  omega

end RatK

end

end QLDF.Algebra
