import TrineBound.Z3

namespace TrineBound

/-- The three involution generators `a, b, c` of `ℤ₂ * ℤ₂ * ℤ₂`. -/
inductive Gen where
  | a | b | c
  deriving DecidableEq, Repr

namespace Gen

def toNat : Gen → Nat
  | .a => 0
  | .b => 1
  | .c => 2

def cmp (x y : Gen) : Ordering :=
  compare x.toNat y.toNat

theorem eq_of_cmp_eq {x y : Gen} (h : cmp x y = .eq) : x = y := by
  cases x <;> cases y <;> simp [cmp, toNat, compare, compareOfLessAndEq] at h <;> rfl

/-- Cyclic signed automorphism `σ(a) = c`, `σ(b) = -a`, `σ(c) = -b`. -/
def sigma : Gen → Int × Gen
  | .a => (1, .c)
  | .b => (-1, .a)
  | .c => (-1, .b)

end Gen

abbrev Word := List Gen

namespace Word

/-- Push one generator onto a reduced word, canceling identical adjacent generators. -/
def reduceStep (g : Gen) : Word → Word
  | [] => [g]
  | h :: t => if g = h then t else g :: h :: t

/-- Full free-product word reduction (`a² = b² = c² = 1`). -/
def reduce : Word → Word
  | [] => []
  | g :: t => reduceStep g (reduce t)

/-- Adjoint of a word (order reversal, since generators are self-adjoint). -/
def adj (w : Word) : Word := w.reverse

/-- Cyclic signed automorphism on words. -/
def sigma : Word → Int × Word
  | [] => (1, [])
  | g :: t =>
    let (s1, g') := g.sigma
    let (s2, t') := sigma t
    (s1 * s2, reduceStep g' t')

def cmpLex : Word → Word → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match Gen.cmp x y with
    | .eq => cmpLex xs ys
    | o => o

def cmp (u v : Word) : Ordering :=
  match compare u.length v.length with
  | .eq => cmpLex u v
  | o => o

theorem eq_of_cmpLex_eq : ∀ {u v : Word}, cmpLex u v = .eq → u = v
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold cmpLex at h
    cases hc : Gen.cmp x y with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq =>
      rw [hc] at h
      rw [Gen.eq_of_cmp_eq hc, eq_of_cmpLex_eq h]

theorem eq_of_cmp_eq {u v : Word} (h : cmp u v = .eq) : u = v := by
  unfold cmp at h
  cases hc : compare u.length v.length with
  | lt => rw [hc] at h; cases h
  | gt => rw [hc] at h; cases h
  | eq =>
    rw [hc] at h
    exact eq_of_cmpLex_eq h

end Word

/-- A unital associative `∗`-algebra over an ordered ring `R`. -/
class StarAlgebra (R : outParam (Type u)) (A : Type v) [OrderedRingWithSqrt3 R] where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  smul : R → A → A
  star : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_zero : ∀ r, smul r zero = zero
  zero_smul : ∀ x, smul OrderedRingWithSqrt3.zero x = zero
  one_smul : ∀ x, smul OrderedRingWithSqrt3.one x = x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (OrderedRingWithSqrt3.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (OrderedRingWithSqrt3.mul r s) x = smul r (smul s x)
  smul_mul_left : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  smul_mul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)
  star_zero : star zero = zero
  star_one : star one = one
  star_add : ∀ x y, star (add x y) = add (star x) (star y)
  star_smul : ∀ r x, star (smul r x) = smul r (star x)
  star_mul : ∀ x y, star (mul x y) = mul (star y) (star x)

namespace StarAlgebra

variable {R : Type u} {A : Type v} [OrderedRingWithSqrt3 R] [StarAlgebra R A]

theorem add_zero (x : A) : add x zero = x := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (x : A) : add (neg x) x = zero := by
  rw [add_comm, add_neg_cancel]

theorem neg_unique {x y : A} (h : add x y = zero) : y = neg x := by
  have h2 := congrArg (add (neg x)) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

theorem neg_smul (r : R) (x : A) : smul (OrderedRingWithSqrt3.neg r) x = neg (smul r x) := by
  apply neg_unique
  rw [← add_smul, OrderedRingWithSqrt3.add_neg_cancel, zero_smul]

theorem neg_one_smul (x : A) : smul (OrderedRingWithSqrt3.neg OrderedRingWithSqrt3.one) x = neg x := by
  rw [neg_smul, one_smul]

theorem mul_zero (x : A) : mul x zero = zero := by
  have h : mul x (smul (OrderedRingWithSqrt3.zero (R := R)) (zero : A)) = zero := by
    rw [smul_mul_right, zero_smul]
  rw [smul_zero] at h
  exact h

theorem zero_mul (x : A) : mul zero x = zero := by
  have h : mul (smul (OrderedRingWithSqrt3.zero (R := R)) (zero : A)) x = zero := by
    rw [smul_mul_left, zero_smul]
  rw [smul_zero] at h
  exact h

theorem mul_neg (x y : A) : mul x (neg y) = neg (mul x y) := by
  apply neg_unique
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (x y : A) : mul (neg x) y = neg (mul x y) := by
  apply neg_unique
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem neg_neg (x : A) : neg (neg x) = x :=
  (neg_unique (neg_add_cancel x)).symm

theorem neg_mul_neg (x y : A) : mul (neg x) (neg y) = mul x y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem star_neg (x : A) : star (neg x) = neg (star x) := by
  apply neg_unique
  rw [← star_add, add_neg_cancel, star_zero]

end StarAlgebra

/-- A triple of self-adjoint involutions `(a, b, c)` in a unital `∗`-algebra `A`. -/
structure InvolutionTriple (R : Type u) (A : Type v) [OrderedRingWithSqrt3 R] [StarAlgebra R A] where
  a : A
  b : A
  c : A
  a_star : StarAlgebra.star a = a
  b_star : StarAlgebra.star b = b
  c_star : StarAlgebra.star c = c
  a_sq : StarAlgebra.mul a a = StarAlgebra.one
  b_sq : StarAlgebra.mul b b = StarAlgebra.one
  c_sq : StarAlgebra.mul c c = StarAlgebra.one

namespace InvolutionTriple

variable {R : Type u} {A : Type v} [OrderedRingWithSqrt3 R] [StarAlgebra R A]

/-- Cyclic shift `(a, b, c) ↦ (c, -a, -b)` preserves the involution triple axioms. -/
def cycle (T : InvolutionTriple R A) : InvolutionTriple R A where
  a := T.c
  b := StarAlgebra.neg T.a
  c := StarAlgebra.neg T.b
  a_star := T.c_star
  b_star := by rw [StarAlgebra.star_neg, T.a_star]
  c_star := by rw [StarAlgebra.star_neg, T.b_star]
  a_sq := T.c_sq
  b_sq := by rw [StarAlgebra.neg_mul_neg, T.a_sq]
  c_sq := by rw [StarAlgebra.neg_mul_neg, T.b_sq]

def evalGen (T : InvolutionTriple R A) : Gen → A
  | .a => T.a
  | .b => T.b
  | .c => T.c

theorem evalGen_star (T : InvolutionTriple R A) (g : Gen) :
    StarAlgebra.star (T.evalGen g) = T.evalGen g := by
  cases g
  · exact T.a_star
  · exact T.b_star
  · exact T.c_star

theorem evalGen_sq (T : InvolutionTriple R A) (g : Gen) :
    StarAlgebra.mul (T.evalGen g) (T.evalGen g) = StarAlgebra.one := by
  cases g
  · exact T.a_sq
  · exact T.b_sq
  · exact T.c_sq

def evalWord (T : InvolutionTriple R A) : Word → A
  | [] => StarAlgebra.one
  | g :: t => StarAlgebra.mul (T.evalGen g) (T.evalWord t)

theorem evalWord_append (T : InvolutionTriple R A) (u v : Word) :
    T.evalWord (u ++ v) = StarAlgebra.mul (T.evalWord u) (T.evalWord v) := by
  induction u with
  | nil => rw [List.nil_append, evalWord, StarAlgebra.one_mul]
  | cons g t ih => rw [List.cons_append, evalWord, evalWord, ih, StarAlgebra.mul_assoc]

theorem evalWord_reduceStep (T : InvolutionTriple R A) (g : Gen) (w : Word) :
    T.evalWord (Word.reduceStep g w) = StarAlgebra.mul (T.evalGen g) (T.evalWord w) := by
  cases w with
  | nil => rfl
  | cons h t =>
    unfold Word.reduceStep
    by_cases hgh : g = h
    · subst hgh
      simp [evalWord, ← StarAlgebra.mul_assoc, evalGen_sq, StarAlgebra.one_mul]
    · simp [hgh, evalWord]

theorem evalWord_reduce (T : InvolutionTriple R A) (w : Word) :
    T.evalWord (Word.reduce w) = T.evalWord w := by
  induction w with
  | nil => rfl
  | cons g t ih => rw [Word.reduce, evalWord_reduceStep, ih, evalWord]

theorem evalWord_adj (T : InvolutionTriple R A) (w : Word) :
    T.evalWord (Word.adj w) = StarAlgebra.star (T.evalWord w) := by
  induction w with
  | nil => exact (StarAlgebra.star_one (A := A)).symm
  | cons g t ih =>
    unfold Word.adj
    rw [List.reverse_cons, evalWord_append, evalWord, evalWord, StarAlgebra.mul_one,
        evalWord, StarAlgebra.star_mul, evalGen_star]
    change StarAlgebra.mul (T.evalWord (Word.adj t)) (T.evalGen g) = _
    rw [ih]

theorem evalWord_sigma (T : InvolutionTriple R A) (w : Word) :
    let (s, w') := Word.sigma w
    StarAlgebra.smul (OrderedRingWithSqrt3.ofInt (R := R) s) (T.evalWord w') = T.cycle.evalWord w := by
  induction w with
  | nil =>
    simp [Word.sigma, evalWord, OrderedRingWithSqrt3.ofInt_one, StarAlgebra.one_smul]
  | cons g t ih =>
    simp only [Word.sigma]
    have hgen : StarAlgebra.smul (OrderedRingWithSqrt3.ofInt (R := R) g.sigma.1) (T.evalGen g.sigma.2) =
        T.cycle.evalGen g := by
      cases g
      · simp [Gen.sigma, evalGen, cycle, OrderedRingWithSqrt3.ofInt_one, StarAlgebra.one_smul]
      · simp [Gen.sigma, evalGen, cycle, OrderedRingWithSqrt3.ofInt_neg, OrderedRingWithSqrt3.ofInt_one,
              StarAlgebra.neg_one_smul]
      · simp [Gen.sigma, evalGen, cycle, OrderedRingWithSqrt3.ofInt_neg, OrderedRingWithSqrt3.ofInt_one,
              StarAlgebra.neg_one_smul]
    rw [evalWord_reduceStep, evalWord, OrderedRingWithSqrt3.ofInt_mul,
        StarAlgebra.mul_smul, ← StarAlgebra.smul_mul_right, ← StarAlgebra.smul_mul_left, hgen, ih]

end InvolutionTriple

/-- Formal `ℤ[√3]`-linear combinations of words in `ℤ₂ * ℤ₂ * ℤ₂`. -/
abbrev Poly := List (Word × Z3)

namespace Poly

def zero : Poly := []
def term (w : Word) (c : Z3) : Poly := [(Word.reduce w, c)]
def add (p q : Poly) : Poly := p ++ q
def smul (c : Z3) (p : Poly) : Poly := p.map fun (w, z) => (w, c * z)
def mul (p q : Poly) : Poly :=
  p.flatMap fun (w1, z1) => q.map fun (w2, z2) => (Word.reduce (w1 ++ w2), z1 * z2)
def star (p : Poly) : Poly := p.map fun (w, z) => (Word.adj w, z)
def sigma (p : Poly) : Poly :=
  p.map fun (w, z) =>
    let (s, w') := Word.sigma w
    (w', Z3.ofInt s * z)

/-- Insert `(w, c)` into a canonical sorted list (merging equal words and dropping zeros). -/
def insertCanon (w : Word) (c : Z3) : Poly → Poly
  | [] => if c == 0 then [] else [(w, c)]
  | (u, d) :: rest =>
    match Word.cmp w u with
    | .lt => if c == 0 then (u, d) :: rest else (w, c) :: (u, d) :: rest
    | .eq =>
      let s := c + d
      if s == 0 then rest else (u, s) :: rest
    | .gt => (u, d) :: insertCanon w c rest

/-- Canonical normal form of a polynomial in `ℤ[√3][ℤ₂ * ℤ₂ * ℤ₂]`. -/
def canon : Poly → Poly
  | [] => []
  | (w, c) :: rest => insertCanon (Word.reduce w) c (canon rest)

section Eval

variable {R : Type u} {A : Type v} [OrderedRingWithSqrt3 R] [StarAlgebra R A]

def eval (T : InvolutionTriple R A) : Poly → A
  | [] => StarAlgebra.zero
  | (w, c) :: rest =>
    StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) c) (T.evalWord w)) (eval T rest)

theorem eval_add (T : InvolutionTriple R A) (p q : Poly) :
    eval T (add p q) = StarAlgebra.add (eval T p) (eval T q) := by
  induction p with
  | nil => rw [add, List.nil_append, eval, StarAlgebra.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨w, c⟩
    change eval T ((w, c) :: add tl q) = StarAlgebra.add (eval T ((w, c) :: tl)) (eval T q)
    simp only [eval]
    rw [ih, StarAlgebra.add_assoc]

theorem eval_smul (T : InvolutionTriple R A) (c : Z3) (p : Poly) :
    eval T (smul c p) = StarAlgebra.smul (Z3.toRing (R := R) c) (eval T p) := by
  induction p with
  | nil => simp [smul, eval, StarAlgebra.smul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨w, z⟩
    change eval T ((w, c * z) :: smul c tl) = StarAlgebra.smul (Z3.toRing (R := R) c) (eval T ((w, z) :: tl))
    simp only [eval]
    rw [ih, Z3.toRing_mul, StarAlgebra.mul_smul, StarAlgebra.smul_add]

theorem eval_mul_term (T : InvolutionTriple R A) (w1 : Word) (z1 : Z3) (q : Poly) :
    eval T (q.map fun (w2, z2) => (Word.reduce (w1 ++ w2), z1 * z2)) =
    StarAlgebra.mul (StarAlgebra.smul (Z3.toRing (R := R) z1) (T.evalWord w1)) (eval T q) := by
  induction q with
  | nil => simp [eval, StarAlgebra.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨w2, z2⟩
    simp only [List.map_cons, eval]
    rw [ih, T.evalWord_reduce, T.evalWord_append, Z3.toRing_mul,
        StarAlgebra.left_distrib, StarAlgebra.smul_mul_right, StarAlgebra.smul_mul_left,
        StarAlgebra.smul_mul_left, StarAlgebra.mul_smul, ← StarAlgebra.mul_smul (Z3.toRing (R := R) z2),
        OrderedRingWithSqrt3.mul_comm (Z3.toRing (R := R) z2), StarAlgebra.mul_smul]

theorem eval_mul (T : InvolutionTriple R A) (p q : Poly) :
    eval T (mul p q) = StarAlgebra.mul (eval T p) (eval T q) := by
  induction p with
  | nil => simp [mul, eval, StarAlgebra.zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨w1, z1⟩
    simp only [mul, List.flatMap_cons]
    change eval T (add (q.map fun (w2, z2) => (Word.reduce (w1 ++ w2), z1 * z2)) (mul tl q)) = _
    rw [eval_add, eval_mul_term, ih, eval, StarAlgebra.right_distrib]

theorem eval_star (T : InvolutionTriple R A) (p : Poly) :
    eval T (star p) = StarAlgebra.star (eval T p) := by
  induction p with
  | nil => simp [star, eval, StarAlgebra.star_zero]
  | cons hd tl ih =>
    rcases hd with ⟨w, z⟩
    change eval T ((Word.adj w, z) :: star tl) = StarAlgebra.star (eval T ((w, z) :: tl))
    simp only [eval]
    rw [ih, T.evalWord_adj, StarAlgebra.star_add, StarAlgebra.star_smul]

theorem eval_sigma (T : InvolutionTriple R A) (p : Poly) :
    eval T (sigma p) = eval T.cycle p := by
  induction p with
  | nil => simp [sigma, eval]
  | cons hd tl ih =>
    rcases hd with ⟨w, z⟩
    change eval T (((Word.sigma w).2, Z3.ofInt (Word.sigma w).1 * z) :: sigma tl) =
      eval T.cycle ((w, z) :: tl)
    simp only [eval]
    rw [ih, Z3.toRing_mul, Z3.toRing_ofInt, OrderedRingWithSqrt3.mul_comm,
        StarAlgebra.mul_smul, T.evalWord_sigma]

theorem eval_insertCanon (T : InvolutionTriple R A) (w : Word) (c : Z3) (acc : Poly) :
    eval T (insertCanon w c acc) =
    StarAlgebra.add (StarAlgebra.smul (Z3.toRing (R := R) c) (T.evalWord w)) (eval T acc) := by
  induction acc with
  | nil =>
    unfold insertCanon
    by_cases hc : (c == 0) = true
    · have hc0 : c = 0 := eq_of_beq hc
      subst hc0
      simp [eval, Z3.toRing_zero, StarAlgebra.zero_smul, StarAlgebra.zero_add]
    · simp [hc, eval]
  | cons hd tl ih =>
    rcases hd with ⟨u, d⟩
    unfold insertCanon
    cases hcmp : Word.cmp w u with
    | lt =>
      by_cases hc : (c == 0) = true
      · have hc0 : c = 0 := eq_of_beq hc
        subst hc0
        simp [eval, Z3.toRing_zero, StarAlgebra.zero_smul, StarAlgebra.zero_add]
      · simp [hc, eval]
    | eq =>
      have hwu : w = u := Word.eq_of_cmp_eq hcmp
      subst hwu
      simp only
      by_cases hs : (c + d == 0) = true
      · have hs0 : c + d = 0 := eq_of_beq hs
        simp only [hs, ↓reduceIte, eval]
        rw [← StarAlgebra.add_assoc, ← StarAlgebra.add_smul, ← Z3.toRing_add, hs0,
            Z3.toRing_zero, StarAlgebra.zero_smul, StarAlgebra.zero_add]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, eval]
        rw [Z3.toRing_add, StarAlgebra.add_smul, StarAlgebra.add_assoc]
    | gt =>
      simp only [eval]
      rw [ih, ← StarAlgebra.add_assoc,
          StarAlgebra.add_comm (StarAlgebra.smul (Z3.toRing (R := R) d) (T.evalWord u)),
          StarAlgebra.add_assoc]

theorem eval_canon (T : InvolutionTriple R A) (p : Poly) :
    eval T (canon p) = eval T p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, c⟩
    simp only [canon, eval]
    rw [eval_insertCanon, T.evalWord_reduce, ih]

/-- Any two polynomials with equal canonical forms evaluate identically in every `∗`-algebra. -/
theorem eval_eq_of_canon_eq (T : InvolutionTriple R A) {p q : Poly} (h : canon p = canon q) :
    eval T p = eval T q := by
  rw [← eval_canon T p, h, eval_canon T q]

end Eval

end Poly

end TrineBound
