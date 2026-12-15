namespace TrineBound

/-- Exact ring `ℤ[√3]`, represented as `a + b * √3` with `a, b : Int`. -/
structure Z3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z3

def zero : Z3 := ⟨0, 0⟩
def one : Z3 := ⟨1, 0⟩
def s3 : Z3 := ⟨0, 1⟩
def ofInt (n : Int) : Z3 := ⟨n, 0⟩

def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z3) : Z3 := ⟨-x.a, -x.b⟩
def sub (x y : Z3) : Z3 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z3) : Z3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero Z3 := ⟨zero⟩
instance : One Z3 := ⟨one⟩
instance : Add Z3 := ⟨add⟩
instance : Neg Z3 := ⟨neg⟩
instance : Sub Z3 := ⟨sub⟩
instance : Mul Z3 := ⟨mul⟩

/-- Exact decidable positivity predicate for `a + b * √3 > 0`. -/
def isPos (x : Z3) : Bool :=
  if x.a ≥ 0 && x.b ≥ 0 then
    (x.a > 0) || (x.b > 0)
  else if x.a ≤ 0 && x.b ≤ 0 then
    false
  else if x.a > 0 then
    x.a * x.a > 3 * x.b * x.b
  else
    3 * x.b * x.b > x.a * x.a

end Z3

/-- An ordered commutative ring (in particular, `ℝ`) containing a positive square root of 3. -/
class OrderedRingWithSqrt3 (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  s3 : R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_of_lt : ∀ {x y}, lt x y → le x y
  lt_irrefl : ∀ x, ¬ lt x x
  lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z
  lt_of_le_of_lt : ∀ {x y z}, le x y → lt y z → lt x z
  add_le_add_left : ∀ {x y}, le x y → ∀ z, le (add z x) (add z y)
  add_lt_add_left : ∀ {x y}, lt x y → ∀ z, lt (add z x) (add z y)
  mul_nonneg : ∀ {x y}, le zero x → le zero y → le zero (mul x y)
  mul_pos : ∀ {x y}, lt zero x → lt zero y → lt zero (mul x y)
  lt_or_le : ∀ x y, lt x y ∨ le y x
  zero_lt_one : lt zero one
  s3_pos : lt zero s3
  s3_sq : mul s3 s3 = add (add one one) one

namespace OrderedRingWithSqrt3

variable {R : Type u} [OrderedRingWithSqrt3 R]

def sub (x y : R) : R := add x (neg y)

theorem add_zero (x : R) : add x zero = x := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (x : R) : add (neg x) x = zero := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (x : R) : mul x one = x := by
  rw [mul_comm, one_mul]

theorem right_distrib (x y z : R) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_zero (x : R) : mul x zero = zero := by
  have h : add (mul x zero) (mul x zero) = add (mul x zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (add (neg (mul x zero))) h
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

theorem zero_mul (x : R) : mul zero x = zero := by
  rw [mul_comm, mul_zero]

theorem neg_unique {x y : R} (h : add x y = zero) : y = neg x := by
  have h2 := congrArg (add (neg x)) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

theorem neg_zero : neg (zero : R) = zero :=
  (neg_unique (zero_add zero)).symm

theorem neg_neg (x : R) : neg (neg x) = x :=
  (neg_unique (neg_add_cancel x)).symm

theorem neg_add (x y : R) : neg (add x y) = add (neg x) (neg y) := by
  symm
  apply neg_unique
  rw [add_assoc, ← add_assoc y (neg x) (neg y), add_comm y (neg x),
      add_assoc (neg x) y (neg y), add_neg_cancel, add_zero, add_neg_cancel]

theorem mul_neg (x y : R) : mul x (neg y) = neg (mul x y) := by
  apply neg_unique
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (x y : R) : mul (neg x) y = neg (mul x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (x y : R) : mul (neg x) (neg y) = mul x y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {x y : R} (h : le x y) (z : R) : le (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : R} (h : lt x y) (z : R) : lt (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_pos {x y : R} (hx : lt zero x) (hy : lt zero y) : lt zero (add x y) := by
  have h1 : lt (add zero zero) (add x zero) := add_lt_add_right hx zero
  rw [zero_add, add_zero] at h1
  have h2 : lt (add x zero) (add x y) := add_lt_add_left hy x
  rw [add_zero] at h2
  exact lt_of_le_of_lt (le_of_lt h1) h2

theorem add_pos_of_pos_of_nonneg {x y : R} (hx : lt zero x) (hy : le zero y) : lt zero (add x y) := by
  have h2 : le (add x zero) (add x y) := add_le_add_left hy x
  rw [add_zero] at h2
  exact lt_of_lt_of_le hx h2

theorem add_pos_of_nonneg_of_pos {x y : R} (hx : le zero x) (hy : lt zero y) : lt zero (add x y) := by
  rw [add_comm]; exact add_pos_of_pos_of_nonneg hy hx

theorem add_nonneg {x y : R} (hx : le zero x) (hy : le zero y) : le zero (add x y) := by
  have h := add_le_add hx hy
  rw [zero_add] at h
  exact h

theorem le_iff_sub_nonneg {x y : R} : le x y ↔ le zero (sub y x) := by
  constructor
  · intro h
    have h1 := add_le_add_right h (neg x)
    rw [add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h x
    rw [zero_add, sub, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1

theorem lt_iff_sub_pos {x y : R} : lt x y ↔ lt zero (sub y x) := by
  constructor
  · intro h
    have h1 := add_lt_add_right h (neg x)
    rw [add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h x
    rw [zero_add, sub, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1

theorem nonneg_of_mul_pos_nonneg {c x : R} (hc : lt zero c) (hcx : le zero (mul c x)) :
    le zero x := by
  rcases lt_or_le x zero with hlt | hge
  · have hnx : lt zero (neg x) := by
      have h := add_lt_add_right hlt (neg x)
      rw [add_neg_cancel, zero_add] at h
      exact h
    have hp : lt zero (mul c (neg x)) := mul_pos hc hnx
    rw [mul_neg] at hp
    have hsum : lt zero (add (mul c x) (neg (mul c x))) :=
      add_pos_of_nonneg_of_pos hcx hp
    rw [add_neg_cancel] at hsum
    exact False.elim (lt_irrefl zero hsum)
  · exact hge

theorem pos_of_mul_pos_pos {c x : R} (hc : lt zero c) (hcx : lt zero (mul c x)) :
    lt zero x := by
  rcases lt_or_le zero x with hpos | hle
  · exact hpos
  · have hnx : le zero (neg x) := by
      have h := add_le_add_right hle (neg x)
      rw [add_neg_cancel, zero_add] at h
      exact h
    have hnn : le zero (mul c (neg x)) := mul_nonneg (le_of_lt hc) hnx
    rw [mul_neg] at hnn
    have hsum : lt zero (add (mul c x) (neg (mul c x))) :=
      add_pos_of_pos_of_nonneg hcx hnn
    rw [add_neg_cancel] at hsum
    exact False.elim (lt_irrefl zero hsum)

/-- Natural-number cast into `R`. -/
def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

theorem ofNat_zero : ofNat (R := R) 0 = zero := rfl
theorem ofNat_one : ofNat (R := R) 1 = one := zero_add one

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat, ofNat, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ofNat, ih, left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : le zero (ofNat (R := R) n) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih => exact add_nonneg ih (le_of_lt zero_lt_one)

theorem ofNat_pos {n : Nat} (hn : n > 0) : lt zero (ofNat (R := R) n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos (ofNat_nonneg k) zero_lt_one

/-- Integer cast into `R`. -/
def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem ofInt_zero : ofInt (R := R) 0 = zero := rfl
theorem ofInt_one : ofInt (R := R) 1 = one := zero_add one

theorem ofInt_neg (n : Int) : ofInt (R := R) (-n) = neg (ofInt n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact neg_zero.symm
    | succ m => rfl
  | negSucc m => exact (neg_neg _).symm

theorem ofInt_add_nat_neg (m n : Nat) :
    ofInt (R := R) (Int.ofNat m + Int.negSucc n) = add (ofNat m) (neg (ofNat (n + 1))) := by
  change ofInt (Int.subNatNat m (n + 1)) = add (ofNat m) (neg (ofNat (n + 1)))
  by_cases h : m ≥ n + 1
  · have hsub : Int.subNatNat m (n + 1) = Int.ofNat (m - (n + 1)) := by
      simp [Int.subNatNat, Nat.sub_eq_zero_of_le h]
    rw [hsub, ofInt]
    have hsplit : m = (m - (n + 1)) + (n + 1) := (Nat.sub_add_cancel h).symm
    have hrhs : add (ofNat (R := R) ((m - (n + 1)) + (n + 1))) (neg (ofNat (n + 1))) = ofNat (m - (n + 1)) := by
      rw [ofNat_add, add_assoc, add_neg_cancel, add_zero]
    rw [← hsplit] at hrhs
    exact hrhs.symm
  · have hlt : m < n + 1 := Nat.lt_of_not_le h
    have hle : m ≤ n := Nat.le_of_lt_succ hlt
    have hsub : Int.subNatNat m (n + 1) = Int.negSucc (n - m) := by
      have hpos : (n + 1) - m = (n - m) + 1 := Nat.succ_sub hle
      simp [Int.subNatNat, hpos]
    rw [hsub, ofInt]
    have hsplit : n + 1 = (n - m + 1) + m := by omega
    have hrhs : add (ofNat (R := R) m) (neg (ofNat (n + 1))) = neg (ofNat (n - m + 1)) := by
      rw [hsplit, ofNat_add, neg_add, add_comm (neg (ofNat (n - m + 1))) (neg (ofNat m)),
          ← add_assoc, add_neg_cancel, zero_add]
    exact hrhs.symm

theorem ofInt_add (x y : Int) : ofInt (R := R) (x + y) = add (ofInt x) (ofInt y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact ofNat_add m n
    | negSucc n => exact ofInt_add_nat_neg m n
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [Int.add_comm, add_comm]
      exact ofInt_add_nat_neg n m
    | negSucc n =>
      change ofInt (Int.negSucc (m + n + 1)) = add (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [ofInt, ← neg_add, ← ofNat_add]
      congr 2
      omega

theorem ofInt_sub (x y : Int) : ofInt (R := R) (x - y) = sub (ofInt x) (ofInt y) := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg]; rfl

theorem ofInt_mul (x y : Int) : ofInt (R := R) (x * y) = mul (ofInt x) (ofInt y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1)))
        cases h0 : m * (n + 1) with
        | zero => rfl
        | succ k => rfl
      rw [h, ofInt_neg, ofInt, ofInt, ofInt, ofNat_mul, mul_neg]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n))
        cases h0 : (m + 1) * n with
        | zero => rfl
        | succ k => rfl
      rw [h, ofInt_neg, ofInt, ofInt, ofInt, ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := rfl
      rw [h, ofInt, ofInt, ofInt, ofNat_mul, neg_mul_neg]

theorem ofInt_nonneg {n : Int} (hn : n ≥ 0) : le zero (ofInt (R := R) n) := by
  cases n with
  | ofNat k => exact ofNat_nonneg k
  | negSucc k => exact False.elim (by omega)

theorem ofInt_pos {n : Int} (hn : n > 0) : lt zero (ofInt (R := R) n) := by
  cases n with
  | ofNat k =>
    have hk : k > 0 := by
      cases k with
      | zero => exact False.elim (Int.lt_irrefl 0 hn)
      | succ j => exact Nat.succ_pos j
    exact ofNat_pos hk
  | negSucc k => exact False.elim (by omega)

theorem ofInt_three : ofInt (R := R) 3 = add (add one one) one := by
  show add (add (add zero one) one) one = add (add one one) one
  rw [zero_add]

end OrderedRingWithSqrt3

namespace Z3

/-- Canonical ring homomorphism `ℤ[√3] → R`. -/
def toRing {R : Type u} [OrderedRingWithSqrt3 R] (x : Z3) : R :=
  OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt x.a)
    (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt x.b) OrderedRingWithSqrt3.s3)

theorem toRing_zero {R : Type u} [OrderedRingWithSqrt3 R] :
    toRing (R := R) 0 = OrderedRingWithSqrt3.zero := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt 0)
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt 0) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.zero
  rw [OrderedRingWithSqrt3.ofInt_zero, OrderedRingWithSqrt3.zero_mul, OrderedRingWithSqrt3.add_zero]

theorem toRing_one {R : Type u} [OrderedRingWithSqrt3 R] :
    toRing (R := R) 1 = OrderedRingWithSqrt3.one := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt 1)
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt 0) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.one
  rw [OrderedRingWithSqrt3.ofInt_one, OrderedRingWithSqrt3.ofInt_zero,
      OrderedRingWithSqrt3.zero_mul, OrderedRingWithSqrt3.add_zero]

theorem toRing_ofInt {R : Type u} [OrderedRingWithSqrt3 R] (n : Int) :
    toRing (R := R) (Z3.ofInt n) = OrderedRingWithSqrt3.ofInt n := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt n)
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt 0) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.ofInt n
  rw [OrderedRingWithSqrt3.ofInt_zero, OrderedRingWithSqrt3.zero_mul, OrderedRingWithSqrt3.add_zero]

theorem toRing_s3 {R : Type u} [OrderedRingWithSqrt3 R] :
    toRing (R := R) Z3.s3 = OrderedRingWithSqrt3.s3 := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt 0)
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt 1) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.s3
  rw [OrderedRingWithSqrt3.ofInt_zero, OrderedRingWithSqrt3.ofInt_one,
      OrderedRingWithSqrt3.one_mul, OrderedRingWithSqrt3.zero_add]

theorem toRing_add {R : Type u} [OrderedRingWithSqrt3 R] (x y : Z3) :
    toRing (R := R) (x + y) = OrderedRingWithSqrt3.add (toRing x) (toRing y) := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt (x.a + y.a))
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (x.b + y.b)) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.add
      (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt x.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt x.b) OrderedRingWithSqrt3.s3))
      (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt y.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt y.b) OrderedRingWithSqrt3.s3))
  rw [OrderedRingWithSqrt3.ofInt_add, OrderedRingWithSqrt3.ofInt_add, OrderedRingWithSqrt3.right_distrib]
  rw [OrderedRingWithSqrt3.add_assoc, ← OrderedRingWithSqrt3.add_assoc (OrderedRingWithSqrt3.ofInt y.a),
      OrderedRingWithSqrt3.add_comm (OrderedRingWithSqrt3.ofInt y.a),
      OrderedRingWithSqrt3.add_assoc, OrderedRingWithSqrt3.add_assoc]

theorem toRing_neg {R : Type u} [OrderedRingWithSqrt3 R] (x : Z3) :
    toRing (R := R) (-x) = OrderedRingWithSqrt3.neg (toRing x) := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt (-x.a))
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (-x.b)) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.neg
      (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt x.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt x.b) OrderedRingWithSqrt3.s3))
  rw [OrderedRingWithSqrt3.ofInt_neg, OrderedRingWithSqrt3.ofInt_neg,
      OrderedRingWithSqrt3.neg_mul, OrderedRingWithSqrt3.neg_add]

theorem toRing_sub {R : Type u} [OrderedRingWithSqrt3 R] (x y : Z3) :
    toRing (R := R) (x - y) = OrderedRingWithSqrt3.sub (toRing x) (toRing y) := by
  have h : x - y = x + (-y) := by
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    show Z3.mk (xa - ya) (xb - yb) = Z3.mk (xa + -ya) (xb + -yb)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [h, toRing_add, toRing_neg]; rfl

theorem toRing_mul {R : Type u} [OrderedRingWithSqrt3 R] (x y : Z3) :
    toRing (R := R) (x * y) = OrderedRingWithSqrt3.mul (toRing x) (toRing y) := by
  show OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt (x.a * y.a + 3 * x.b * y.b))
      (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (x.a * y.b + x.b * y.a)) OrderedRingWithSqrt3.s3) =
    OrderedRingWithSqrt3.mul
      (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt x.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt x.b) OrderedRingWithSqrt3.s3))
      (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt y.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt y.b) OrderedRingWithSqrt3.s3))
  rw [OrderedRingWithSqrt3.ofInt_add, OrderedRingWithSqrt3.ofInt_mul, OrderedRingWithSqrt3.ofInt_mul,
      OrderedRingWithSqrt3.ofInt_mul, OrderedRingWithSqrt3.ofInt_add,
      OrderedRingWithSqrt3.ofInt_mul, OrderedRingWithSqrt3.ofInt_mul]
  rw [OrderedRingWithSqrt3.left_distrib, OrderedRingWithSqrt3.right_distrib,
      OrderedRingWithSqrt3.right_distrib, OrderedRingWithSqrt3.right_distrib]
  have hsq : OrderedRingWithSqrt3.mul
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.b) OrderedRingWithSqrt3.s3)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) y.b) OrderedRingWithSqrt3.s3) =
      OrderedRingWithSqrt3.mul
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) 3) (OrderedRingWithSqrt3.ofInt (R := R) x.b))
        (OrderedRingWithSqrt3.ofInt (R := R) y.b) := by
    rw [OrderedRingWithSqrt3.mul_assoc,
        ← OrderedRingWithSqrt3.mul_assoc OrderedRingWithSqrt3.s3 (OrderedRingWithSqrt3.ofInt (R := R) y.b) OrderedRingWithSqrt3.s3,
        OrderedRingWithSqrt3.mul_comm OrderedRingWithSqrt3.s3 (OrderedRingWithSqrt3.ofInt (R := R) y.b),
        OrderedRingWithSqrt3.mul_assoc (OrderedRingWithSqrt3.ofInt (R := R) y.b) OrderedRingWithSqrt3.s3 OrderedRingWithSqrt3.s3,
        OrderedRingWithSqrt3.s3_sq, ← OrderedRingWithSqrt3.ofInt_three]
    rw [← OrderedRingWithSqrt3.mul_assoc (OrderedRingWithSqrt3.ofInt (R := R) x.b) (OrderedRingWithSqrt3.ofInt (R := R) y.b),
        OrderedRingWithSqrt3.mul_comm
          (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.b) (OrderedRingWithSqrt3.ofInt (R := R) y.b)),
        OrderedRingWithSqrt3.mul_assoc]
  have h1 : OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.a)
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) y.b) OrderedRingWithSqrt3.s3) =
      OrderedRingWithSqrt3.mul
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.a) (OrderedRingWithSqrt3.ofInt (R := R) y.b))
        OrderedRingWithSqrt3.s3 := by
    rw [OrderedRingWithSqrt3.mul_assoc]
  have h2 : OrderedRingWithSqrt3.mul
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.b) OrderedRingWithSqrt3.s3)
        (OrderedRingWithSqrt3.ofInt (R := R) y.a) =
      OrderedRingWithSqrt3.mul
        (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (R := R) x.b) (OrderedRingWithSqrt3.ofInt (R := R) y.a))
        OrderedRingWithSqrt3.s3 := by
    rw [OrderedRingWithSqrt3.mul_assoc,
        OrderedRingWithSqrt3.mul_comm OrderedRingWithSqrt3.s3 (OrderedRingWithSqrt3.ofInt (R := R) y.a),
        ← OrderedRingWithSqrt3.mul_assoc]
  rw [hsq, h1, h2]
  have hperm : ∀ p q r s : R,
      OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.add p q) (OrderedRingWithSqrt3.add r s) =
      OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.add p s) (OrderedRingWithSqrt3.add r q) := by
    intro p q r s
    rw [OrderedRingWithSqrt3.add_assoc p q,
        OrderedRingWithSqrt3.add_comm r s,
        ← OrderedRingWithSqrt3.add_assoc q s r,
        OrderedRingWithSqrt3.add_comm q s,
        OrderedRingWithSqrt3.add_assoc s q r,
        ← OrderedRingWithSqrt3.add_assoc p s,
        OrderedRingWithSqrt3.add_comm q r]
  exact hperm _ _ _ _

/-- Soundness of `Z3.isPos`: if `x.isPos = true`, then `0 < x.toRing` in every `OrderedRingWithSqrt3 R`. -/
theorem toRing_pos_of_isPos {R : Type u} [OrderedRingWithSqrt3 R] {x : Z3}
    (hx : x.isPos = true) :
    OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero (toRing (R := R) x) := by
  unfold isPos at hx
  split at hx
  · rename_i hge
    have ha : x.a ≥ 0 := by simp at hge; omega
    have hb : x.b ≥ 0 := by simp at hge; omega
    have hor : x.a > 0 ∨ x.b > 0 := by simp at hx; exact hx
    rcases hor with ha_pos | hb_pos
    · exact OrderedRingWithSqrt3.add_pos_of_pos_of_nonneg
        (OrderedRingWithSqrt3.ofInt_pos ha_pos)
        (OrderedRingWithSqrt3.mul_nonneg (OrderedRingWithSqrt3.ofInt_nonneg hb)
          (OrderedRingWithSqrt3.le_of_lt OrderedRingWithSqrt3.s3_pos))
    · exact OrderedRingWithSqrt3.add_pos_of_nonneg_of_pos
        (OrderedRingWithSqrt3.ofInt_nonneg ha)
        (OrderedRingWithSqrt3.mul_pos (OrderedRingWithSqrt3.ofInt_pos hb_pos)
          OrderedRingWithSqrt3.s3_pos)
  · split at hx
    · exact False.elim (Bool.noConfusion hx)
    · split at hx
      · rename_i h1 h2 ha_pos
        have hb_neg : x.b < 0 := by
          have : ¬(x.a ≥ 0 ∧ x.b ≥ 0) := by simpa using h1
          omega
        have hc : OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero (toRing (R := R) ⟨x.a, -x.b⟩) := by
          show OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero
            (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt x.a)
              (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt (-x.b)) OrderedRingWithSqrt3.s3))
          exact OrderedRingWithSqrt3.add_pos (OrderedRingWithSqrt3.ofInt_pos ha_pos)
            (OrderedRingWithSqrt3.mul_pos (OrderedRingWithSqrt3.ofInt_pos (by omega))
              OrderedRingWithSqrt3.s3_pos)
        have hmul : Z3.mul ⟨x.a, -x.b⟩ x = Z3.ofInt (x.a * x.a - 3 * x.b * x.b) := by
          show Z3.mk (x.a * x.a + 3 * (-x.b) * x.b) (x.a * x.b + (-x.b) * x.a) =
               Z3.mk (x.a * x.a - 3 * x.b * x.b) 0
          congr 1
          · have h3 : 3 * (-x.b) * x.b = -(3 * x.b * x.b) := by
              rw [Int.mul_neg, Int.neg_mul]
            rw [h3, ← Int.sub_eq_add_neg]
          · rw [Int.neg_mul, Int.mul_comm x.b x.a, Int.add_right_neg]
        have hprod : OrderedRingWithSqrt3.mul (toRing (R := R) ⟨x.a, -x.b⟩) (toRing (R := R) x) =
            OrderedRingWithSqrt3.ofInt (x.a * x.a - 3 * x.b * x.b) := by
          rw [← toRing_mul]
          change toRing (Z3.mul ⟨x.a, -x.b⟩ x) = _
          rw [hmul, toRing_ofInt]
        have hpos_prod : OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero
            (OrderedRingWithSqrt3.mul (toRing (R := R) ⟨x.a, -x.b⟩) (toRing (R := R) x)) := by
          rw [hprod]
          exact OrderedRingWithSqrt3.ofInt_pos (by simp at hx; omega)
        exact OrderedRingWithSqrt3.pos_of_mul_pos_pos hc hpos_prod
      · rename_i h1 h2 hnot_apos
        have ha_neg : x.a < 0 := by
          have : ¬(x.a ≤ 0 ∧ x.b ≤ 0) := by simpa using h2
          have : ¬(x.a ≥ 0 ∧ x.b ≥ 0) := by simpa using h1
          omega
        have hb_pos : x.b > 0 := by
          have : ¬(x.a ≤ 0 ∧ x.b ≤ 0) := by simpa using h2
          omega
        have hc : OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero (toRing (R := R) ⟨-x.a, x.b⟩) := by
          show OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero
            (OrderedRingWithSqrt3.add (OrderedRingWithSqrt3.ofInt (-x.a))
              (OrderedRingWithSqrt3.mul (OrderedRingWithSqrt3.ofInt x.b) OrderedRingWithSqrt3.s3))
          exact OrderedRingWithSqrt3.add_pos (OrderedRingWithSqrt3.ofInt_pos (by omega))
            (OrderedRingWithSqrt3.mul_pos (OrderedRingWithSqrt3.ofInt_pos hb_pos)
              OrderedRingWithSqrt3.s3_pos)
        have hmul : Z3.mul ⟨-x.a, x.b⟩ x = Z3.ofInt (3 * x.b * x.b - x.a * x.a) := by
          show Z3.mk ((-x.a) * x.a + 3 * x.b * x.b) ((-x.a) * x.b + x.b * x.a) =
               Z3.mk (3 * x.b * x.b - x.a * x.a) 0
          congr 1
          · rw [Int.neg_mul, Int.add_comm, ← Int.sub_eq_add_neg]
          · rw [Int.neg_mul, Int.mul_comm x.b x.a, Int.add_left_neg]
        have hprod : OrderedRingWithSqrt3.mul (toRing (R := R) ⟨-x.a, x.b⟩) (toRing (R := R) x) =
            OrderedRingWithSqrt3.ofInt (3 * x.b * x.b - x.a * x.a) := by
          rw [← toRing_mul]
          change toRing (Z3.mul ⟨-x.a, x.b⟩ x) = _
          rw [hmul, toRing_ofInt]
        have hpos_prod : OrderedRingWithSqrt3.lt OrderedRingWithSqrt3.zero
            (OrderedRingWithSqrt3.mul (toRing (R := R) ⟨-x.a, x.b⟩) (toRing (R := R) x)) := by
          rw [hprod]
          exact OrderedRingWithSqrt3.ofInt_pos (by simp at hx; omega)
        exact OrderedRingWithSqrt3.pos_of_mul_pos_pos hc hpos_prod

end Z3

end TrineBound
