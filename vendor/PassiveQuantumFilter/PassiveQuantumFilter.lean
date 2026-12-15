/-
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Architecture-Dependent Decoherence Suppression in Passive Quantum Networks:
   Irreducible Channel Mixing, Squared Rate Gaps, and the Price in Dwell Time"
  (AIRR Record ARR-2026-4F7SF8FXM18ANAXH, v2)

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

set_option autoImplicit false

namespace PassiveQuantumFilter

/-! ## Section 1: Minimal Commutative Ring, Integral Domain, Ordered Field, and Star-Ring Abstractions -/

class CommRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_neg : ∀ a : α, add a (neg a) = zero
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : α, mul a b = mul b a
  one_mul : ∀ a : α, mul one a = a
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)

class IntegralDomain (α : Type) extends CommRing α where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : α, mul a b = zero → a = zero ∨ b = zero

class OrderedField (K : Type) extends IntegralDomain K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff : ∀ a b : K, lt a b ↔ le a b ∧ a ≠ b
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

class StarCommRing (α : Type) extends CommRing α where
  conj : α → α
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b : α, conj (add a b) = add (conj a) (conj b)
  conj_neg : ∀ a : α, conj (neg a) = neg (conj a)
  conj_mul : ∀ a b : α, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a : α, conj (conj a) = a

section RingHelpers

variable {α : Type} [CommRing α]

local infixl:65 " +ᵣ " => CommRing.add
local prefix:75 "-ᵣ" => CommRing.neg
local infixl:70 " *ᵣ " => CommRing.mul

def rsub (a b : α) : α := a +ᵣ (-ᵣ b)

theorem add_zero_r (a : α) : a +ᵣ CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add_r (a : α) : (-ᵣ a) +ᵣ a = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_neg]

theorem mul_one_r (a : α) : a *ᵣ CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib_r (a b c : α) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel_r {a b c : α} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 : (-ᵣ c) +ᵣ (c +ᵣ a) = (-ᵣ c) +ᵣ (c +ᵣ b) := congrArg ((-ᵣ c) +ᵣ ·) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, neg_add_r, CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero_r (a : α) : a *ᵣ CommRing.zero = CommRing.zero := by
  have h : (a *ᵣ CommRing.zero) +ᵣ (a *ᵣ CommRing.zero) = (a *ᵣ CommRing.zero) +ᵣ CommRing.zero := by
    rw [← CommRing.left_distrib, CommRing.zero_add, add_zero_r]
  exact add_left_cancel_r h

theorem zero_mul_r (a : α) : CommRing.zero *ᵣ a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero_r]

theorem neg_unique_r {a b : α} (h : a +ᵣ b = CommRing.zero) : b = -ᵣ a := by
  apply add_left_cancel_r (c := a)
  rw [h, CommRing.add_neg]

theorem neg_zero_r : -ᵣ (CommRing.zero : α) = CommRing.zero := by
  symm
  exact neg_unique_r (CommRing.zero_add CommRing.zero)

theorem neg_neg_r (a : α) : -ᵣ (-ᵣ a) = a := by
  symm
  exact neg_unique_r (neg_add_r a)

theorem mul_neg_r (a b : α) : a *ᵣ (-ᵣ b) = -ᵣ (a *ᵣ b) := by
  apply neg_unique_r
  rw [← CommRing.left_distrib, CommRing.add_neg, mul_zero_r]

theorem neg_mul_r (a b : α) : (-ᵣ a) *ᵣ b = -ᵣ (a *ᵣ b) := by
  rw [CommRing.mul_comm, mul_neg_r, CommRing.mul_comm]

theorem neg_add_distrib_r (a b : α) : -ᵣ (a +ᵣ b) = (-ᵣ a) +ᵣ (-ᵣ b) := by
  symm
  apply neg_unique_r
  calc
    (a +ᵣ b) +ᵣ ((-ᵣ a) +ᵣ (-ᵣ b))
        = (a +ᵣ (-ᵣ a)) +ᵣ (b +ᵣ (-ᵣ b)) := by
          rw [CommRing.add_assoc, ← CommRing.add_assoc b, CommRing.add_comm b (-ᵣ a),
              CommRing.add_assoc (-ᵣ a), ← CommRing.add_assoc]
    _ = CommRing.zero +ᵣ CommRing.zero := by rw [CommRing.add_neg, CommRing.add_neg]
    _ = CommRing.zero := CommRing.zero_add _

theorem rsub_self (a : α) : rsub a a = CommRing.zero := CommRing.add_neg a

theorem rsub_eq_zero_iff (a b : α) : rsub a b = CommRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : rsub a b +ᵣ b = CommRing.zero +ᵣ b := congrArg (· +ᵣ b) h
    unfold rsub at h1
    rw [CommRing.add_assoc, neg_add_r, add_zero_r, CommRing.zero_add] at h1
    exact h1
  · intro h; subst h; exact rsub_self a

theorem mul_rsub_r (a b c : α) : a *ᵣ rsub b c = rsub (a *ᵣ b) (a *ᵣ c) := by
  unfold rsub
  rw [CommRing.left_distrib, mul_neg_r]

theorem rsub_mul_r (a b c : α) : rsub a b *ᵣ c = rsub (a *ᵣ c) (b *ᵣ c) := by
  unfold rsub
  rw [right_distrib_r, neg_mul_r]

theorem mul_swap4 (a b c d : α) : (a *ᵣ b) *ᵣ (c *ᵣ d) = (a *ᵣ c) *ᵣ (b *ᵣ d) := by
  rw [CommRing.mul_assoc, ← CommRing.mul_assoc b c d, CommRing.mul_comm b c,
      CommRing.mul_assoc c b d, ← CommRing.mul_assoc]

theorem add_swap4 (a b c d : α) : (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
  rw [CommRing.add_assoc, ← CommRing.add_assoc b c d, CommRing.add_comm b c,
      CommRing.add_assoc c b d, ← CommRing.add_assoc]

end RingHelpers

/-! ## Section 2: Exact Rational Passivity No-Go (Proposition 3.1) -/

/-- A real-symmetric 2x2 matrix quadratic P(x) = P0 + x P1 + x^2 P2 in common-denominator cleared integers. -/
structure SymQuadInt where
  a0 : Int
  b0 : Int
  c0 : Int
  a1 : Int
  b1 : Int
  c1 : Int
  a2 : Int
  b2 : Int
  c2 : Int

/-- Exact 6-scaled basis polynomial 6*R(x) = 6*R0 + x*(6*R1) + x^2*(6*R2). -/
def sixR : SymQuadInt :=
  { a0 := 5,  b0 := -2, c0 := 5
    a1 := -4, b1 := -2, c1 := -11
    a2 := 4,  b2 := 4,  c2 := 6 }

/-- Evaluate 4 * (P(p/2) * (v1, v2)) in exact integers (calibration nodes have denominator dividing 2). -/
def evalAction4 (P : SymQuadInt) (p v1 v2 : Int) : Int × Int :=
  let m11 := 4 * P.a0 + 2 * p * P.a1 + p * p * P.a2
  let m12 := 4 * P.b0 + 2 * p * P.b1 + p * p * P.b2
  let m22 := 4 * P.c0 + 2 * p * P.c1 + p * p * P.c2
  (m11 * v1 + m12 * v2, m12 * v1 + m22 * v2)

/-- Proposition 3.1(a): R(x_j) v_j = 0 at all four calibration pairs (x_j, v_j). -/
theorem prop31_R_annihilates_calibrations :
    evalAction4 sixR 1 1 2 = (0, 0) ∧
    evalAction4 sixR 2 0 1 = (0, 0) ∧
    evalAction4 sixR 3 (-1) 2 = (0, 0) ∧
    evalAction4 sixR 7 (-1) 1 = (0, 0) := by
  decide

/-- Proposition 3.1(b): Exact affine uniqueness of the 8x9 rational calibration system. -/
theorem prop31_affine_uniqueness (P : SymQuadInt) (D : Int)
    (h1 : evalAction4 P 1 1 2 = (4 * D * 1, 4 * D * 2))
    (h2 : evalAction4 P 2 0 1 = (4 * D * 0, 4 * D * 1))
    (h3 : evalAction4 P 3 (-1) 2 = (4 * D * (-1), 4 * D * 2))
    (h4 : evalAction4 P 7 (-1) 1 = (4 * D * (-1), 4 * D * 1)) :
    5 * (P.b0) = (-2) * (P.a0 - D) ∧
    5 * (P.c0 - D) = 5 * (P.a0 - D) ∧
    5 * P.a1 = (-4) * (P.a0 - D) ∧
    5 * P.b1 = (-2) * (P.a0 - D) ∧
    5 * P.c1 = (-11) * (P.a0 - D) ∧
    5 * P.a2 = 4 * (P.a0 - D) ∧
    5 * P.b2 = 4 * (P.a0 - D) ∧
    5 * P.c2 = 6 * (P.a0 - D) := by
  simp only [evalAction4, Prod.mk.injEq] at h1 h2 h3 h4
  omega

/-- Proposition 3.1(c): Exact determinant and Rayleigh witnesses for R(0) and R(5/2). -/
theorem prop31_witness_identities :
    (sixR.a0 * sixR.c0 - sixR.b0 * sixR.b0 = 21) ∧
    (let r11 := 4 * sixR.a0 + 10 * sixR.a1 + 25 * sixR.a2
     let r12 := 4 * sixR.b0 + 10 * sixR.b1 + 25 * sixR.b2
     let r22 := 4 * sixR.c0 + 10 * sixR.c1 + 25 * sixR.c2
     r11 = 80 ∧ r12 = 72 ∧ r22 = 60 ∧
     r11 * r22 - r12 * r12 = -384 ∧
     (-9) * (-9) * r11 + 2 * (-9) * 10 * r12 + 10 * 10 * r22 = -480) := by
  decide

/-- Proposition 3.1(d) (Complete Passivity No-Go):
    Any calibrated symmetric quadratic obeying the passivity bound at x=0 (along e_1)
    and x=5/2 (along w = (-9,10)) must equal the identity identically (tau = 0). -/
theorem prop31_complete_passivity_nogo (P : SymQuadInt) (D : Int)
    (h1 : evalAction4 P 1 1 2 = (4 * D * 1, 4 * D * 2))
    (h2 : evalAction4 P 2 0 1 = (4 * D * 0, 4 * D * 1))
    (h3 : evalAction4 P 3 (-1) 2 = (4 * D * (-1), 4 * D * 2))
    (h4 : evalAction4 P 7 (-1) 1 = (4 * D * (-1), 4 * D * 1))
    (h_pass_0 : P.a0 ≤ D)
    (h_pass_52 :
      let m11 := 4 * P.a0 + 10 * P.a1 + 25 * P.a2
      let m12 := 4 * P.b0 + 10 * P.b1 + 25 * P.b2
      let m22 := 4 * P.c0 + 10 * P.c1 + 25 * P.c2
      (-9) * (-9) * m11 + 2 * (-9) * 10 * m12 + 10 * 10 * m22 ≤ 4 * D * (81 + 100)) :
    P.a0 = D ∧ P.b0 = 0 ∧ P.c0 = D ∧
    P.a1 = 0 ∧ P.b1 = 0 ∧ P.c1 = 0 ∧
    P.a2 = 0 ∧ P.b2 = 0 ∧ P.c2 = 0 := by
  have hu := prop31_affine_uniqueness P D h1 h2 h3 h4
  dsimp only at h_pass_52
  omega

/-! ## Section 3: Exact Six-Port Inner Completion & Calibration (Proposition 4.1 & Proposition 6.2) -/

section SixPortAlgebra

variable {α : Type} [StarCommRing α]

local infixl:65 " +ᵣ " => CommRing.add
local prefix:75 "-ᵣ" => CommRing.neg
local infixl:70 " *ᵣ " => CommRing.mul
local notation "c(" x ")" => StarCommRing.conj x

/-- Balanced Mach-Zehnder unitarity: if 2 * inv2 = 1 and B * conj(B) = 1,
    then p = inv2 * (1 + B) and l = inv2 * (1 - B) satisfy:
      p * conj(p) + l * conj(l) = 1  and  p * conj(l) + l * conj(p) = 0. -/
theorem mz_block_unitary
    (inv2 B : α)
    (h2_inv : (CommRing.one +ᵣ CommRing.one) *ᵣ inv2 = CommRing.one)
    (h2_conj : c(inv2) = inv2)
    (hB : B *ᵣ c(B) = CommRing.one) :
    let p := inv2 *ᵣ (CommRing.one +ᵣ B)
    let l := inv2 *ᵣ rsub CommRing.one B
    (p *ᵣ c(p)) +ᵣ (l *ᵣ c(l)) = CommRing.one ∧
    (p *ᵣ c(l)) +ᵣ (l *ᵣ c(p)) = CommRing.zero := by
  intro p l
  have hp_c : c(p) = inv2 *ᵣ (CommRing.one +ᵣ c(B)) := by
    simp only [p, StarCommRing.conj_mul, h2_conj, StarCommRing.conj_add, StarCommRing.conj_one]
  have hl_c : c(l) = inv2 *ᵣ rsub CommRing.one (c(B)) := by
    simp only [l, rsub, StarCommRing.conj_mul, h2_conj, StarCommRing.conj_add,
      StarCommRing.conj_one, StarCommRing.conj_neg]
  have hA : (CommRing.one +ᵣ B) *ᵣ (CommRing.one +ᵣ c(B)) =
      (CommRing.one +ᵣ CommRing.one) +ᵣ (B +ᵣ c(B)) := by
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r, hB]
    rw [CommRing.add_comm c(B) CommRing.one, add_swap4 CommRing.one B CommRing.one c(B)]
  have hBm : rsub CommRing.one B *ᵣ rsub CommRing.one (c(B)) =
      (CommRing.one +ᵣ CommRing.one) +ᵣ (-ᵣ (B +ᵣ c(B))) := by
    unfold rsub
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r,
      mul_neg_r, neg_mul_r, neg_neg_r, hB, neg_add_distrib_r]
    rw [CommRing.add_comm (-ᵣ c(B)) CommRing.one, add_swap4 CommRing.one (-ᵣ B) CommRing.one (-ᵣ c(B))]
  have h_sum_core :
      ((CommRing.one +ᵣ B) *ᵣ (CommRing.one +ᵣ c(B))) +ᵣ
      (rsub CommRing.one B *ᵣ rsub CommRing.one (c(B))) =
      (CommRing.one +ᵣ CommRing.one) *ᵣ (CommRing.one +ᵣ CommRing.one) := by
    rw [hA, hBm, add_swap4, CommRing.add_neg, add_zero_r, CommRing.left_distrib, mul_one_r]
  have hC : (CommRing.one +ᵣ B) *ᵣ rsub CommRing.one (c(B)) = B +ᵣ (-ᵣ c(B)) := by
    unfold rsub
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r,
      mul_neg_r, neg_add_distrib_r, hB]
    rw [CommRing.add_comm (-ᵣ c(B)) (-ᵣ CommRing.one),
        add_swap4 CommRing.one B (-ᵣ CommRing.one) (-ᵣ c(B)),
        CommRing.add_neg, CommRing.zero_add]
  have hD : rsub CommRing.one B *ᵣ (CommRing.one +ᵣ c(B)) = (-ᵣ B) +ᵣ c(B) := by
    unfold rsub
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r,
      neg_mul_r, hB]
    rw [CommRing.add_comm c(B) (-ᵣ CommRing.one),
        add_swap4 CommRing.one (-ᵣ B) (-ᵣ CommRing.one) c(B),
        CommRing.add_neg, CommRing.zero_add]
  have h_off_core :
      ((CommRing.one +ᵣ B) *ᵣ rsub CommRing.one (c(B))) +ᵣ
      (rsub CommRing.one B *ᵣ (CommRing.one +ᵣ c(B))) = CommRing.zero := by
    rw [hC, hD, add_swap4, CommRing.add_neg, neg_add_r, CommRing.zero_add]
  have factor_inv2 : ∀ x y u v : α,
      ((inv2 *ᵣ x) *ᵣ (inv2 *ᵣ y)) +ᵣ ((inv2 *ᵣ u) *ᵣ (inv2 *ᵣ v)) =
      (inv2 *ᵣ inv2) *ᵣ ((x *ᵣ y) +ᵣ (u *ᵣ v)) := by
    intro x y u v
    rw [mul_swap4 inv2 x inv2 y, mul_swap4 inv2 u inv2 v, ← CommRing.left_distrib]
  constructor
  · rw [hp_c, hl_c]
    dsimp only [p, l]
    rw [factor_inv2, h_sum_core,
        mul_swap4 inv2 inv2 (CommRing.one +ᵣ CommRing.one) (CommRing.one +ᵣ CommRing.one),
        CommRing.mul_comm inv2 (CommRing.one +ᵣ CommRing.one), h2_inv, CommRing.one_mul]
  · rw [hp_c, hl_c]
    dsimp only [p, l]
    rw [factor_inv2, h_off_core, mul_zero_r]

/-- Simple 3x3 matrix and vector operations over any StarCommRing α. -/
abbrev Mat3 (α : Type) := Fin 3 → Fin 3 → α
abbrev Vec3 (α : Type) := Fin 3 → α

def mat3Mul (A B : Mat3 α) : Mat3 α := fun i k =>
  ((A i 0 *ᵣ B 0 k) +ᵣ (A i 1 *ᵣ B 1 k)) +ᵣ (A i 2 *ᵣ B 2 k)

def mat3Add (A B : Mat3 α) : Mat3 α := fun i j => A i j +ᵣ B i j

def mat3Adj (A : Mat3 α) : Mat3 α := fun i j => c(A j i)

def mat3Id : Mat3 α := fun i j => if i = j then CommRing.one else CommRing.zero

def mat3Diag (d0 d1 d2 : α) : Mat3 α := fun i j =>
  if i = j then (match i with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2)
  else CommRing.zero

def mat3Scale (s : α) (A : Mat3 α) : Mat3 α := fun i j => s *ᵣ A i j

def mat3Vec (A : Mat3 α) (v : Vec3 α) : Vec3 α := fun i =>
  ((A i 0 *ᵣ v 0) +ᵣ (A i 1 *ᵣ v 1)) +ᵣ (A i 2 *ᵣ v 2)

theorem mat3Mul_assoc (A B C : Mat3 α) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i k
  simp only [mat3Mul, CommRing.left_distrib, right_distrib_r, CommRing.mul_assoc]
  generalize A i 0 *ᵣ (B 0 0 *ᵣ C 0 k) = a00
  generalize A i 0 *ᵣ (B 0 1 *ᵣ C 1 k) = a01
  generalize A i 0 *ᵣ (B 0 2 *ᵣ C 2 k) = a02
  generalize A i 1 *ᵣ (B 1 0 *ᵣ C 0 k) = a10
  generalize A i 1 *ᵣ (B 1 1 *ᵣ C 1 k) = a11
  generalize A i 1 *ᵣ (B 1 2 *ᵣ C 2 k) = a12
  generalize A i 2 *ᵣ (B 2 0 *ᵣ C 0 k) = a20
  generalize A i 2 *ᵣ (B 2 1 *ᵣ C 1 k) = a21
  generalize A i 2 *ᵣ (B 2 2 *ᵣ C 2 k) = a22
  rw [add_swap4 (a00 +ᵣ a10) a20 (a01 +ᵣ a11) a21,
      add_swap4 a00 a10 a01 a11,
      add_swap4 ((a00 +ᵣ a01) +ᵣ (a10 +ᵣ a11)) (a20 +ᵣ a21) (a02 +ᵣ a12) a22,
      add_swap4 (a00 +ᵣ a01) (a10 +ᵣ a11) a02 a12]

theorem mat3Mul_id_left (A : Mat3 α) : mat3Mul mat3Id A = A := by
  funext i k
  match i with
  | ⟨0, _⟩ => simp [mat3Mul, mat3Id, CommRing.one_mul, zero_mul_r, add_zero_r]
  | ⟨1, _⟩ => simp [mat3Mul, mat3Id, CommRing.one_mul, zero_mul_r, CommRing.zero_add, add_zero_r]
  | ⟨2, _⟩ => simp [mat3Mul, mat3Id, CommRing.one_mul, zero_mul_r, CommRing.zero_add]

theorem mat3Mul_id_right (A : Mat3 α) : mat3Mul A mat3Id = A := by
  funext i k
  match k with
  | ⟨0, _⟩ => simp [mat3Mul, mat3Id, mul_one_r, mul_zero_r, add_zero_r]
  | ⟨1, _⟩ => simp [mat3Mul, mat3Id, mul_one_r, mul_zero_r, CommRing.zero_add, add_zero_r]
  | ⟨2, _⟩ => simp [mat3Mul, mat3Id, mul_one_r, mul_zero_r, CommRing.zero_add]

theorem mat3Add_mul_right (A B C : Mat3 α) :
    mat3Mul (mat3Add A B) C = mat3Add (mat3Mul A C) (mat3Mul B C) := by
  funext i k
  simp only [mat3Mul, mat3Add, right_distrib_r]
  rw [add_swap4 (A i 0 *ᵣ C 0 k) (B i 0 *ᵣ C 0 k) (A i 1 *ᵣ C 1 k) (B i 1 *ᵣ C 1 k),
      add_swap4 (A i 0 *ᵣ C 0 k +ᵣ A i 1 *ᵣ C 1 k) (B i 0 *ᵣ C 0 k +ᵣ B i 1 *ᵣ C 1 k)
                (A i 2 *ᵣ C 2 k) (B i 2 *ᵣ C 2 k)]

theorem mat3Mul_add_left (A B C : Mat3 α) :
    mat3Mul A (mat3Add B C) = mat3Add (mat3Mul A B) (mat3Mul A C) := by
  funext i k
  simp only [mat3Mul, mat3Add, CommRing.left_distrib]
  rw [add_swap4 (A i 0 *ᵣ B 0 k) (A i 0 *ᵣ C 0 k) (A i 1 *ᵣ B 1 k) (A i 1 *ᵣ C 1 k),
      add_swap4 (A i 0 *ᵣ B 0 k +ᵣ A i 1 *ᵣ B 1 k) (A i 0 *ᵣ C 0 k +ᵣ A i 1 *ᵣ C 1 k)
                (A i 2 *ᵣ B 2 k) (A i 2 *ᵣ C 2 k)]

theorem mat3Scale_mul_left (s : α) (A B : Mat3 α) :
    mat3Mul (mat3Scale s A) B = mat3Scale s (mat3Mul A B) := by
  funext i k
  simp only [mat3Mul, mat3Scale, CommRing.left_distrib, CommRing.mul_assoc]

theorem mat3Mul_scale_right (s : α) (A B : Mat3 α) :
    mat3Mul A (mat3Scale s B) = mat3Scale s (mat3Mul A B) := by
  funext i k
  simp only [mat3Mul, mat3Scale, CommRing.left_distrib]
  have pull : ∀ x y : α, x *ᵣ (s *ᵣ y) = s *ᵣ (x *ᵣ y) := by
    intro x y; rw [← CommRing.mul_assoc, CommRing.mul_comm x s, CommRing.mul_assoc]
  simp only [pull]

theorem mat3Adj_mul (A B : Mat3 α) :
    mat3Adj (mat3Mul A B) = mat3Mul (mat3Adj B) (mat3Adj A) := by
  funext i k
  simp only [mat3Adj, mat3Mul, StarCommRing.conj_add, StarCommRing.conj_mul]
  rw [CommRing.mul_comm (c(A k 0)) (c(B 0 i)),
      CommRing.mul_comm (c(A k 1)) (c(B 1 i)),
      CommRing.mul_comm (c(A k 2)) (c(B 2 i))]

theorem mat3Adj_diag (d0 d1 d2 : α) :
    mat3Adj (mat3Diag d0 d1 d2) = mat3Diag (c(d0)) (c(d1)) (c(d2)) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mat3Adj, mat3Diag]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [mat3Adj, mat3Diag]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [mat3Adj, mat3Diag, StarCommRing.conj_zero]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [mat3Adj, mat3Diag]

theorem mat3Diag_mul (a0 a1 a2 b0 b1 b2 : α) :
    mat3Mul (mat3Diag a0 a1 a2) (mat3Diag b0 b1 b2) =
    mat3Diag (a0 *ᵣ b0) (a1 *ᵣ b1) (a2 *ᵣ b2) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, add_zero_r]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, CommRing.zero_add, add_zero_r]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, zero_mul_r, add_zero_r]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [mat3Mul, mat3Diag, mul_zero_r, CommRing.zero_add]

theorem mat3Diag_add (a0 a1 a2 b0 b1 b2 : α) :
    mat3Add (mat3Diag a0 a1 a2) (mat3Diag b0 b1 b2) =
    mat3Diag (a0 +ᵣ b0) (a1 +ᵣ b1) (a2 +ᵣ b2) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mat3Add, mat3Diag]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [mat3Add, mat3Diag]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [mat3Add, mat3Diag, CommRing.zero_add]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [mat3Add, mat3Diag]

theorem mat3Diag_one : mat3Diag (CommRing.one : α) CommRing.one CommRing.one = mat3Id := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Id]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Id]

/-- Signal-row completeness and 3x3 vacuum-complete covariance congruence (Prop. 4.1 & Prop. 6.2). -/
theorem six_port_signal_row_and_vacuum_covariance
    (U Urev J : Mat3 α) (inv2 p0 p1 p2 l0 l1 l2 : α)
    (hU : mat3Mul U (mat3Adj U) = mat3Id)
    (hUrev : mat3Mul Urev (mat3Adj Urev) = mat3Id)
    (h0 : (p0 *ᵣ c(p0)) +ᵣ (l0 *ᵣ c(l0)) = CommRing.one)
    (h1 : (p1 *ᵣ c(p1)) +ᵣ (l1 *ᵣ c(l1)) = CommRing.one)
    (h2 : (p2 *ᵣ c(p2)) +ᵣ (l2 *ᵣ c(l2)) = CommRing.one) :
    let P := mat3Diag p0 p1 p2
    let Ldiag := mat3Diag l0 l1 l2
    let G := mat3Mul (mat3Mul U P) Urev
    let L := mat3Mul U Ldiag
    mat3Add (mat3Mul G (mat3Adj G)) (mat3Mul L (mat3Adj L)) = mat3Id ∧
    mat3Add (mat3Scale inv2 (mat3Add (mat3Mul G (mat3Adj G)) (mat3Mul L (mat3Adj L))))
            (mat3Mul (mat3Mul G J) (mat3Adj G)) =
    mat3Add (mat3Scale inv2 mat3Id) (mat3Mul (mat3Mul G J) (mat3Adj G)) := by
  intro P Ldiag G L
  have hGG : mat3Mul G (mat3Adj G) = mat3Mul (mat3Mul U (mat3Mul P (mat3Adj P))) (mat3Adj U) := by
    simp only [G, mat3Adj_mul]
    rw [mat3Mul_assoc (mat3Mul U P) Urev,
        ← mat3Mul_assoc Urev (mat3Adj Urev), hUrev, mat3Mul_id_left,
        mat3Mul_assoc U P, ← mat3Mul_assoc P (mat3Adj P), ← mat3Mul_assoc U]
  have hLL : mat3Mul L (mat3Adj L) = mat3Mul (mat3Mul U (mat3Mul Ldiag (mat3Adj Ldiag))) (mat3Adj U) := by
    simp only [L, mat3Adj_mul]
    rw [mat3Mul_assoc U Ldiag, ← mat3Mul_assoc Ldiag (mat3Adj Ldiag), ← mat3Mul_assoc U]
  have hPL : mat3Add (mat3Mul P (mat3Adj P)) (mat3Mul Ldiag (mat3Adj Ldiag)) = mat3Id := by
    simp only [P, Ldiag, mat3Adj_diag, mat3Diag_mul, mat3Diag_add, h0, h1, h2, mat3Diag_one]
  have hrow : mat3Add (mat3Mul G (mat3Adj G)) (mat3Mul L (mat3Adj L)) = mat3Id := by
    rw [hGG, hLL, ← mat3Add_mul_right, ← mat3Mul_add_left, hPL, mat3Mul_id_right, hU]
  exact ⟨hrow, by rw [hrow]⟩

/-- Exact delayed tangential calibration (Eq. (9)):
    If U_rev = z^2 * U*, U* U = I_3, and arm g has p_g = 1, then G (U e_g) = z^2 (U e_g). -/
theorem exact_delayed_calibration_arm
    (U : Mat3 α) (z p0 p1 p2 : α)
    (hU_left : mat3Mul (mat3Adj U) U = mat3Id)
    (g : Fin 3)
    (hpg : (match g with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2) = CommRing.one) :
    let Urev := mat3Scale (z *ᵣ z) (mat3Adj U)
    let G := mat3Mul (mat3Mul U (mat3Diag p0 p1 p2)) Urev
    let eg : Vec3 α := fun i => if i = g then CommRing.one else CommRing.zero
    let vg := mat3Vec U eg
    mat3Vec G vg = fun i => (z *ᵣ z) *ᵣ vg i := by
  intro Urev G eg vg
  have hassoc : ∀ (A B : Mat3 α) (v : Vec3 α) (r : Fin 3),
      mat3Vec A (mat3Vec B v) r = mat3Vec (mat3Mul A B) v r := by
    intro A B v r
    simp only [mat3Vec, mat3Mul, CommRing.left_distrib, right_distrib_r, CommRing.mul_assoc]
    generalize A r 0 *ᵣ (B 0 0 *ᵣ v 0) = a00
    generalize A r 0 *ᵣ (B 0 1 *ᵣ v 1) = a01
    generalize A r 0 *ᵣ (B 0 2 *ᵣ v 2) = a02
    generalize A r 1 *ᵣ (B 1 0 *ᵣ v 0) = a10
    generalize A r 1 *ᵣ (B 1 1 *ᵣ v 1) = a11
    generalize A r 1 *ᵣ (B 1 2 *ᵣ v 2) = a12
    generalize A r 2 *ᵣ (B 2 0 *ᵣ v 0) = a20
    generalize A r 2 *ᵣ (B 2 1 *ᵣ v 1) = a21
    generalize A r 2 *ᵣ (B 2 2 *ᵣ v 2) = a22
    symm
    rw [add_swap4 (a00 +ᵣ a10) a20 (a01 +ᵣ a11) a21,
        add_swap4 a00 a10 a01 a11,
        add_swap4 ((a00 +ᵣ a01) +ᵣ (a10 +ᵣ a11)) (a20 +ᵣ a21) (a02 +ᵣ a12) a22,
        add_swap4 (a00 +ᵣ a01) (a10 +ᵣ a11) a02 a12]
  have hGU : mat3Mul G U = mat3Scale (z *ᵣ z) (mat3Mul U (mat3Diag p0 p1 p2)) := by
    simp only [G, Urev]
    rw [mat3Mul_assoc, mat3Scale_mul_left, hU_left, mat3Mul_scale_right, mat3Mul_id_right]
  funext i
  rw [hassoc G U eg i, hGU]
  match hg : g with
  | ⟨0, _⟩ =>
    subst hg
    simp only [hpg] at *
    simp [mat3Vec, mat3Scale, mat3Mul, mat3Diag, eg, vg,
          mul_one_r, mul_zero_r, add_zero_r]
  | ⟨1, _⟩ =>
    subst hg
    simp only [hpg] at *
    simp [mat3Vec, mat3Scale, mat3Mul, mat3Diag, eg, vg,
          mul_one_r, mul_zero_r, CommRing.zero_add, add_zero_r]
  | ⟨2, _⟩ =>
    subst hg
    simp only [hpg] at *
    simp [mat3Vec, mat3Scale, mat3Mul, mat3Diag, eg, vg,
          mul_one_r, mul_zero_r, CommRing.zero_add]

/-- DFT3 exact unitarity (F F* = I_3 and F* F = I_3). -/
theorem dft3_unitary
    (invSqrt3 ω : α)
    (hs3_conj : c(invSqrt3) = invSqrt3)
    (hs3_sq : ((CommRing.one +ᵣ CommRing.one) +ᵣ CommRing.one) *ᵣ (invSqrt3 *ᵣ invSqrt3) = CommRing.one)
    (hω_conj : c(ω) = ω *ᵣ ω)
    (hω_cube : (ω *ᵣ ω) *ᵣ ω = CommRing.one)
    (hω_sum : (CommRing.one +ᵣ ω) +ᵣ (ω *ᵣ ω) = CommRing.zero) :
    let F : Mat3 α := fun a b =>
      invSqrt3 *ᵣ (match (a.val * b.val) % 3 with
                   | 0 => CommRing.one
                   | 1 => ω
                   | _ => ω *ᵣ ω)
    mat3Mul F (mat3Adj F) = mat3Id ∧ mat3Mul (mat3Adj F) F = mat3Id := by
  intro F
  have hω4 : (ω *ᵣ ω) *ᵣ (ω *ᵣ ω) = ω := by
    calc (ω *ᵣ ω) *ᵣ (ω *ᵣ ω) = ((ω *ᵣ ω) *ᵣ ω) *ᵣ ω := (CommRing.mul_assoc _ _ _).symm
      _ = CommRing.one *ᵣ ω := by rw [hω_cube]
      _ = ω := CommRing.one_mul _
  have hω_sq_conj : c(ω *ᵣ ω) = ω := by
    rw [StarCommRing.conj_mul, hω_conj, hω4]
  have h_inv3_sum :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ (invSqrt3 *ᵣ invSqrt3)) +ᵣ (invSqrt3 *ᵣ invSqrt3) = CommRing.one := by
    have h3 : ((CommRing.one +ᵣ CommRing.one) +ᵣ CommRing.one) *ᵣ (invSqrt3 *ᵣ invSqrt3) =
        ((invSqrt3 *ᵣ invSqrt3) +ᵣ (invSqrt3 *ᵣ invSqrt3)) +ᵣ (invSqrt3 *ᵣ invSqrt3) := by
      rw [right_distrib_r, right_distrib_r, CommRing.one_mul]
    rw [← h3, hs3_sq]
  have h_zero1 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ ω) *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω)))) +ᵣ
      ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ (invSqrt3 *ᵣ ω)) = CommRing.one := by
    rw [mul_swap4 invSqrt3 ω invSqrt3 (ω *ᵣ ω), mul_swap4 invSqrt3 (ω *ᵣ ω) invSqrt3 ω,
        CommRing.mul_comm ω (ω *ᵣ ω), hω_cube, mul_one_r, h_inv3_sum]
  have h_diag_swapped :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ (invSqrt3 *ᵣ ω))) +ᵣ
      ((invSqrt3 *ᵣ ω) *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω))) = CommRing.one := by
    rw [CommRing.add_assoc, CommRing.add_comm ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ (invSqrt3 *ᵣ ω)),
        ← CommRing.add_assoc]
    exact h_zero1
  have h_off_core :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ invSqrt3) *ᵣ ω)) +ᵣ
      ((invSqrt3 *ᵣ invSqrt3) *ᵣ (ω *ᵣ ω)) = CommRing.zero := by
    calc
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ (invSqrt3 *ᵣ invSqrt3) *ᵣ ω) +ᵣ (invSqrt3 *ᵣ invSqrt3) *ᵣ (ω *ᵣ ω)
          = (invSqrt3 *ᵣ invSqrt3) *ᵣ ((CommRing.one +ᵣ ω) +ᵣ (ω *ᵣ ω)) := by
            rw [CommRing.left_distrib, CommRing.left_distrib, mul_one_r]
      _ = (invSqrt3 *ᵣ invSqrt3) *ᵣ CommRing.zero := by rw [hω_sum]
      _ = CommRing.zero := mul_zero_r _
  have h_off_core_sw :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ invSqrt3) *ᵣ (ω *ᵣ ω))) +ᵣ
      ((invSqrt3 *ᵣ invSqrt3) *ᵣ ω) = CommRing.zero := by
    rw [CommRing.add_assoc, CommRing.add_comm ((invSqrt3 *ᵣ invSqrt3) *ᵣ (ω *ᵣ ω)),
        ← CommRing.add_assoc]
    exact h_off_core
  have h_off1 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ ω) *ᵣ (invSqrt3 *ᵣ ω))) +ᵣ
      ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω))) = CommRing.zero := by
    rw [mul_swap4 invSqrt3 ω invSqrt3 ω, mul_swap4 invSqrt3 (ω *ᵣ ω) invSqrt3 (ω *ᵣ ω), hω4]
    exact h_off_core_sw
  have h_off6 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω)))) +ᵣ
      ((invSqrt3 *ᵣ ω) *ᵣ (invSqrt3 *ᵣ ω)) = CommRing.zero := by
    rw [mul_swap4 invSqrt3 (ω *ᵣ ω) invSqrt3 (ω *ᵣ ω), mul_swap4 invSqrt3 ω invSqrt3 ω, hω4]
    exact h_off_core
  have h_off2 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ (invSqrt3 *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω)))) +ᵣ
      (invSqrt3 *ᵣ (invSqrt3 *ᵣ ω)) = CommRing.zero := by
    rw [← CommRing.mul_assoc invSqrt3 invSqrt3, ← CommRing.mul_assoc invSqrt3 invSqrt3]
    exact h_off_core_sw
  have h_off3 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ (invSqrt3 *ᵣ (invSqrt3 *ᵣ ω))) +ᵣ
      (invSqrt3 *ᵣ (invSqrt3 *ᵣ (ω *ᵣ ω))) = CommRing.zero := by
    rw [← CommRing.mul_assoc invSqrt3 invSqrt3, ← CommRing.mul_assoc invSqrt3 invSqrt3]
    exact h_off_core
  have h_off4 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ ω) *ᵣ invSqrt3)) +ᵣ
      ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ invSqrt3) = CommRing.zero := by
    rw [CommRing.mul_comm (invSqrt3 *ᵣ ω) invSqrt3, CommRing.mul_comm (invSqrt3 *ᵣ (ω *ᵣ ω)) invSqrt3]
    exact h_off3
  have h_off5 :
      ((invSqrt3 *ᵣ invSqrt3) +ᵣ ((invSqrt3 *ᵣ (ω *ᵣ ω)) *ᵣ invSqrt3)) +ᵣ
      ((invSqrt3 *ᵣ ω) *ᵣ invSqrt3) = CommRing.zero := by
    rw [CommRing.mul_comm (invSqrt3 *ᵣ (ω *ᵣ ω)) invSqrt3, CommRing.mul_comm (invSqrt3 *ᵣ ω) invSqrt3]
    exact h_off2
  constructor
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_inv3_sum
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off2
    | ⟨0, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off3
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_off4
    | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_zero1
    | ⟨1, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off1
    | ⟨2, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_off5
    | ⟨2, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off6
    | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_diag_swapped
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_inv3_sum
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_off3
    | ⟨0, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [hs3_conj, mul_one_r]
      exact h_off2
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off5
    | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_diag_swapped
    | ⟨1, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off6
    | ⟨2, _⟩, ⟨0, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off4
    | ⟨2, _⟩, ⟨1, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_off1
    | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [mat3Mul, mat3Adj, mat3Id, F]
      simp only [StarCommRing.conj_mul, hs3_conj, hω_conj, hω_sq_conj, mul_one_r]
      exact h_zero1

/-- Paraunitary mixer U(z) = F diag(1, z, z^2) F^* satisfies U(z) U(z)^* = I_3, U(z)^* U(z) = I_3,
    and U_rev(z) = F diag(z^2, z, 1) F^* = z^2 U(z)^* whenever z * conj(z) = 1. -/
theorem paraunitary_mixer_identities
    (F : Mat3 α) (z : α)
    (hFFs : mat3Mul F (mat3Adj F) = mat3Id)
    (hFsF : mat3Mul (mat3Adj F) F = mat3Id)
    (hz : z *ᵣ c(z) = CommRing.one) :
    let U := mat3Mul (mat3Mul F (mat3Diag CommRing.one z (z *ᵣ z))) (mat3Adj F)
    let Urev := mat3Mul (mat3Mul F (mat3Diag (z *ᵣ z) z CommRing.one)) (mat3Adj F)
    mat3Mul U (mat3Adj U) = mat3Id ∧
    mat3Mul (mat3Adj U) U = mat3Id ∧
    Urev = mat3Scale (z *ᵣ z) (mat3Adj U) := by
  intro U Urev
  have hcz : c(z) *ᵣ z = CommRing.one := by rw [CommRing.mul_comm, hz]
  have hz2c : (z *ᵣ z) *ᵣ (c(z) *ᵣ c(z)) = CommRing.one := by
    rw [mul_swap4 z z c(z) c(z), hz, CommRing.one_mul]
  have hcz2 : (c(z) *ᵣ c(z)) *ᵣ (z *ᵣ z) = CommRing.one := by rw [CommRing.mul_comm, hz2c]
  have hUadj : mat3Adj U = mat3Mul (mat3Mul F (mat3Diag CommRing.one (c(z)) (c(z) *ᵣ c(z)))) (mat3Adj F) := by
    simp only [U, mat3Adj_mul, mat3Adj_diag, StarCommRing.conj_one, StarCommRing.conj_mul]
    have hFF : mat3Adj (mat3Adj F) = F := by
      funext i j; exact StarCommRing.conj_conj (F i j)
    rw [hFF, mat3Mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hUadj]
    simp only [U]
    rw [mat3Mul_assoc (mat3Mul F (mat3Diag CommRing.one z (z *ᵣ z))) (mat3Adj F),
        ← mat3Mul_assoc (mat3Adj F) (mat3Mul F _),
        ← mat3Mul_assoc (mat3Adj F) F, hFsF, mat3Mul_id_left,
        mat3Mul_assoc F (mat3Diag CommRing.one z (z *ᵣ z)),
        ← mat3Mul_assoc (mat3Diag CommRing.one z (z *ᵣ z)),
        mat3Diag_mul, CommRing.one_mul, hz, hz2c, mat3Diag_one, mat3Mul_id_left, hFFs]
  · rw [hUadj]
    simp only [U]
    rw [mat3Mul_assoc (mat3Mul F (mat3Diag CommRing.one (c(z)) (c(z) *ᵣ c(z)))) (mat3Adj F),
        ← mat3Mul_assoc (mat3Adj F) (mat3Mul F _),
        ← mat3Mul_assoc (mat3Adj F) F, hFsF, mat3Mul_id_left,
        mat3Mul_assoc F (mat3Diag CommRing.one (c(z)) (c(z) *ᵣ c(z))),
        ← mat3Mul_assoc (mat3Diag CommRing.one (c(z)) (c(z) *ᵣ c(z))),
        mat3Diag_mul, CommRing.one_mul, hcz, hcz2, mat3Diag_one, mat3Mul_id_left, hFFs]
  · rw [hUadj]
    have hdiag_sc : mat3Diag (z *ᵣ z) z CommRing.one =
        mat3Scale (z *ᵣ z) (mat3Diag CommRing.one (c(z)) (c(z) *ᵣ c(z))) := by
      funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Scale, mul_one_r]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨0, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Scale]; rw [CommRing.mul_assoc, hz, mul_one_r]
      | ⟨1, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨2, _⟩, ⟨0, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨2, _⟩, ⟨1, _⟩ => simp [mat3Diag, mat3Scale, mul_zero_r]
      | ⟨2, _⟩, ⟨2, _⟩ => simp [mat3Diag, mat3Scale, hz2c]
    simp only [Urev, hdiag_sc, mat3Mul_scale_right, mat3Scale_mul_left]

end SixPortAlgebra

/-! ## Section 4: Node Counting, Full Spark, and Root-Count Obstruction (Lemmas 4.2-4.3 & Thm 5.1) -/

/-- Lemma 4.2 integer-counting core:
    Every open rational interval (a/d, b/d) of length > k (b - a > k * d, d > 0)
    contains at least k strictly increasing integers m0, ..., m0 + k - 1. -/
theorem open_interval_contains_k_integers (a b d : Int) (k : Nat) (hd : 0 < d)
    (hlen : (k : Int) * d < b - a) :
    ∃ m0 : Int, ∀ j : Nat, j < k → a < (m0 + (j : Int)) * d ∧ (m0 + (j : Int)) * d < b := by
  refine ⟨a / d + 1, ?_⟩
  intro j hj
  have hrem : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hmod_nonneg : 0 ≤ a % d := Int.emod_nonneg a (by omega)
  have hmod_lt : a % d < d := Int.emod_lt_of_pos a hd
  have h1 : a < (a / d + 1) * d := by
    have : (a / d + 1) * d = d * (a / d) + d := by rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    omega
  have h2 : (a / d + 1) * d ≤ a + d := by
    have : (a / d + 1) * d = d * (a / d) + d := by rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    omega
  have hj_nonneg : (0 : Int) ≤ (j : Int) * d := Int.mul_nonneg (by omega) (by omega)
  have hjd : (j : Int) * d ≤ ((k : Int) - 1) * d :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hexpand : ((a / d + 1) + (j : Int)) * d = (a / d + 1) * d + (j : Int) * d := Int.add_mul _ _ _
  have hkd : ((k : Int) - 1) * d = (k : Int) * d - d := by rw [Int.sub_mul, Int.one_mul]
  constructor <;> omega

/-- Root-count threshold for Theorem 5.1: 3S - 5 > S + 4 iff S >= 5. -/
theorem root_count_threshold (S : Nat) : (S + 4 < 3 * S - 5) ↔ (5 ≤ S) := by
  omega

section VandermondeAndRoots

variable {α : Type} [IntegralDomain α]

local infixl:65 " +ᵣ " => CommRing.add
local prefix:75 "-ᵣ" => CommRing.neg
local infixl:70 " *ᵣ " => CommRing.mul

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : α) : α :=
  (a11 *ᵣ rsub (a22 *ᵣ a33) (a23 *ᵣ a32)) +ᵣ
  ((-ᵣ (a12 *ᵣ rsub (a21 *ᵣ a33) (a23 *ᵣ a31))) +ᵣ
   (a13 *ᵣ rsub (a21 *ᵣ a32) (a22 *ᵣ a31)))

/-- Lemma 4.3(a): Exact 3x3 Vandermonde determinant over any IntegralDomain. -/
theorem vandermonde_3x3_det (t1 t2 t3 : α) :
    det3 CommRing.one CommRing.one CommRing.one
         t1 t2 t3
         (t1 *ᵣ t1) (t2 *ᵣ t2) (t3 *ᵣ t3) =
    (rsub t2 t1 *ᵣ rsub t3 t1) *ᵣ rsub t3 t2 := by
  unfold det3 rsub
  simp only [CommRing.one_mul, CommRing.left_distrib, right_distrib_r,
    mul_neg_r, neg_mul_r, neg_neg_r, neg_add_distrib_r, CommRing.mul_assoc]
  have m1 : t2 *ᵣ (t3 *ᵣ t3) = (t2 *ᵣ t3) *ᵣ t3 := (CommRing.mul_assoc t2 t3 t3).symm
  have m2 : t3 *ᵣ (t2 *ᵣ t2) = (t2 *ᵣ t3) *ᵣ t2 := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm t3 t2]
  have m3 : t1 *ᵣ (t3 *ᵣ t3) = (t1 *ᵣ t3) *ᵣ t3 := (CommRing.mul_assoc t1 t3 t3).symm
  have m4 : t3 *ᵣ (t1 *ᵣ t1) = (t1 *ᵣ t3) *ᵣ t1 := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm t3 t1]
  have m5 : t1 *ᵣ (t2 *ᵣ t2) = (t1 *ᵣ t2) *ᵣ t2 := (CommRing.mul_assoc t1 t2 t2).symm
  have m6 : t2 *ᵣ (t1 *ᵣ t1) = (t1 *ᵣ t2) *ᵣ t1 := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm t2 t1]
  have r3 : t2 *ᵣ (t1 *ᵣ t3) = t1 *ᵣ (t2 *ᵣ t3) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm t2 t1, CommRing.mul_assoc]
  have r4 : t1 *ᵣ (t1 *ᵣ t3) = (t1 *ᵣ t3) *ᵣ t1 := by rw [CommRing.mul_comm t1 (t1 *ᵣ t3)]
  have r5 : t2 *ᵣ (t3 *ᵣ t2) = (t2 *ᵣ t3) *ᵣ t2 := by rw [CommRing.mul_comm t2 (t3 *ᵣ t2), CommRing.mul_comm t3 t2]
  have r6 : t1 *ᵣ (t3 *ᵣ t2) = t1 *ᵣ (t2 *ᵣ t3) := by rw [CommRing.mul_comm t3 t2]
  have r7 : t2 *ᵣ (t1 *ᵣ t2) = (t1 *ᵣ t2) *ᵣ t2 := by rw [CommRing.mul_comm t2 (t1 *ᵣ t2)]
  have r8 : t1 *ᵣ (t1 *ᵣ t2) = (t1 *ᵣ t2) *ᵣ t1 := by rw [CommRing.mul_comm t1 (t1 *ᵣ t2)]
  rw [m1, m2, m3, m4, m5, m6, r3, r4, r5, r6, r7, r8]
  generalize (t2 *ᵣ t3) *ᵣ t3 = A
  generalize (t2 *ᵣ t3) *ᵣ t2 = B
  generalize (t1 *ᵣ t3) *ᵣ t3 = C
  generalize (t1 *ᵣ t3) *ᵣ t1 = D
  generalize (t1 *ᵣ t2) *ᵣ t2 = E
  generalize (t1 *ᵣ t2) *ᵣ t1 = F
  generalize t1 *ᵣ (t2 *ᵣ t3) = X
  symm
  calc
    ((A +ᵣ -ᵣ C) +ᵣ (-ᵣ X +ᵣ D)) +ᵣ ((-ᵣ B +ᵣ X) +ᵣ (E +ᵣ -ᵣ F))
        = ((A +ᵣ -ᵣ C) +ᵣ (-ᵣ B +ᵣ X)) +ᵣ ((-ᵣ X +ᵣ D) +ᵣ (E +ᵣ -ᵣ F)) :=
          add_swap4 (A +ᵣ -ᵣ C) (-ᵣ X +ᵣ D) (-ᵣ B +ᵣ X) (E +ᵣ -ᵣ F)
    _ = ((A +ᵣ -ᵣ B) +ᵣ (-ᵣ C +ᵣ X)) +ᵣ ((-ᵣ X +ᵣ D) +ᵣ (E +ᵣ -ᵣ F)) := by
          rw [add_swap4 A (-ᵣ C) (-ᵣ B) X]
    _ = (A +ᵣ -ᵣ B) +ᵣ ((-ᵣ C +ᵣ X) +ᵣ ((-ᵣ X +ᵣ D) +ᵣ (E +ᵣ -ᵣ F))) := CommRing.add_assoc _ _ _
    _ = (A +ᵣ -ᵣ B) +ᵣ (((-ᵣ C +ᵣ X) +ᵣ (-ᵣ X +ᵣ D)) +ᵣ (E +ᵣ -ᵣ F)) := by
          rw [CommRing.add_assoc (-ᵣ C +ᵣ X)]
    _ = (A +ᵣ -ᵣ B) +ᵣ (((-ᵣ C +ᵣ D) +ᵣ (X +ᵣ -ᵣ X)) +ᵣ (E +ᵣ -ᵣ F)) := by
          rw [CommRing.add_comm (-ᵣ X) D, add_swap4 (-ᵣ C) X D (-ᵣ X)]
    _ = (A +ᵣ -ᵣ B) +ᵣ (((-ᵣ C +ᵣ D) +ᵣ CommRing.zero) +ᵣ (E +ᵣ -ᵣ F)) := by
          rw [CommRing.add_neg]
    _ = (A +ᵣ -ᵣ B) +ᵣ ((-ᵣ C +ᵣ D) +ᵣ (E +ᵣ -ᵣ F)) := by rw [add_zero_r]

/-- Lemma 4.3(b): Full-spark nonzero determinant for pairwise distinct t1, t2, t3. -/
theorem vandermonde_full_spark_nonzero (t1 t2 t3 : α)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    det3 CommRing.one CommRing.one CommRing.one
         t1 t2 t3
         (t1 *ᵣ t1) (t2 *ᵣ t2) (t3 *ᵣ t3) ≠ CommRing.zero := by
  rw [vandermonde_3x3_det]
  intro h
  rcases IntegralDomain.mul_eq_zero _ _ h with h1 | h3
  · rcases IntegralDomain.mul_eq_zero _ _ h1 with ha | hb
    · exact h12 ((rsub_eq_zero_iff t2 t1).mp ha).symm
    · exact h13 ((rsub_eq_zero_iff t3 t1).mp hb).symm
  · exact h23 ((rsub_eq_zero_iff t3 t2).mp h3).symm

/-- Horner polynomial evaluation (lowest degree coefficient first). -/
def polyEval (p : List α) (x : α) : α :=
  match p with
  | [] => CommRing.zero
  | c :: cs => c +ᵣ (x *ᵣ polyEval cs x)

/-- Exact Euclidean / synthetic division by (x - r) over any IntegralDomain. -/
theorem poly_rem_factor (c : α) (cs : List α) (r : α) :
    ∃ q : List α, q.length = cs.length ∧
      ∀ x : α, polyEval (c :: cs) x = polyEval (c :: cs) r +ᵣ (rsub x r *ᵣ polyEval q x) := by
  induction cs generalizing c with
  | nil =>
    refine ⟨[], rfl, fun x => ?_⟩
    simp [polyEval, mul_zero_r, add_zero_r]
  | cons c1 cs1 ih =>
    rcases ih c1 with ⟨q1, hlen1, heval1⟩
    refine ⟨polyEval (c1 :: cs1) r :: q1, by simp [hlen1], fun x => ?_⟩
    change c +ᵣ (x *ᵣ polyEval (c1 :: cs1) x) =
      (c +ᵣ (r *ᵣ polyEval (c1 :: cs1) r)) +ᵣ (rsub x r *ᵣ (polyEval (c1 :: cs1) r +ᵣ (x *ᵣ polyEval q1 x)))
    rw [heval1 x]
    unfold rsub
    generalize polyEval (c1 :: cs1) r = Er
    generalize polyEval q1 x = Q1
    rw [CommRing.left_distrib x Er ((x +ᵣ -ᵣ r) *ᵣ Q1),
        CommRing.left_distrib (x +ᵣ -ᵣ r) Er (x *ᵣ Q1),
        right_distrib_r x (-ᵣ r) Er, neg_mul_r,
        ← CommRing.mul_assoc x (x +ᵣ -ᵣ r) Q1, CommRing.mul_comm x (x +ᵣ -ᵣ r),
        CommRing.mul_assoc (x +ᵣ -ᵣ r) x Q1,
        ← CommRing.add_assoc (c +ᵣ r *ᵣ Er),
        CommRing.add_assoc c (r *ᵣ Er),
        ← CommRing.add_assoc (r *ᵣ Er) (x *ᵣ Er),
        CommRing.add_comm (r *ᵣ Er) (x *ᵣ Er),
        CommRing.add_assoc (x *ᵣ Er) (r *ᵣ Er),
        CommRing.add_neg, add_zero_r, CommRing.add_assoc]

def PairwiseDistinct (xs : List α) : Prop :=
  match xs with
  | [] => True
  | r :: rs => (∀ y ∈ rs, y ≠ r) ∧ PairwiseDistinct rs

/-- Theorem 5.1 Polynomial Root-Count Obstruction (over any IntegralDomain):
    Any polynomial p of length <= n (degree <= n - 1) vanishing at n pairwise distinct points
    vanishes identically at every x. -/
theorem poly_identically_zero_of_roots :
    ∀ (n : Nat) (p : List α) (roots : List α),
      p.length ≤ n →
      n ≤ roots.length →
      PairwiseDistinct roots →
      (∀ z ∈ roots, polyEval p z = CommRing.zero) →
      ∀ x : α, polyEval p x = CommRing.zero := by
  intro n
  induction n with
  | zero =>
    intro p _ hplen _ _ _ x
    cases p with
    | nil => rfl
    | cons _ _ => simp at hplen
  | succ m ih =>
    intro p roots hplen hmlen hdist hroots x
    cases p with
    | nil => rfl
    | cons c cs =>
      cases roots with
      | nil => simp at hmlen
      | cons r rs =>
        have hr : polyEval (c :: cs) r = CommRing.zero := hroots r (by simp)
        rcases poly_rem_factor c cs r with ⟨q, hqlen, hqeval⟩
        have hq_roots : ∀ z ∈ rs, polyEval q z = CommRing.zero := by
          intro z hz
          have hqz : polyEval (c :: cs) z = CommRing.zero := hroots z (by simp [hz])
          rw [hqeval z, hr, CommRing.zero_add] at hqz
          rcases IntegralDomain.mul_eq_zero _ _ hqz with hdiff | hqz0
          · exfalso
            exact hdist.1 z hz ((rsub_eq_zero_iff z r).mp hdiff)
          · exact hqz0
        have hq_len : q.length ≤ m := by
          simp [hqlen] at hplen ⊢
          omega
        have hrs_len : m ≤ rs.length := by
          simp at hmlen
          omega
        have hqx : polyEval q x = CommRing.zero := ih q rs hq_len hrs_len hdist.2 hq_roots x
        rw [hqeval x, hr, hqx, mul_zero_r, CommRing.zero_add]

end VandermondeAndRoots

/-! ## Section 5: Sharpened Poisson-Kernel Bounds & Delay-Price Pigeonhole Core (Theorem 7.1) -/

section DelayPriceAlgebra

variable {K : Type} [OrderedField K]

local infixl:65 " +ₖ " => CommRing.add
local prefix:75 "-ₖ" => CommRing.neg
local infixl:70 " *ₖ " => CommRing.mul
local infix:50 " ≤ₖ " => OrderedField.le
local infix:50 " <ₖ " => OrderedField.lt

theorem add_le_add_right_k {a b c : K} (h : a ≤ₖ b) : (a +ₖ c) ≤ₖ (b +ₖ c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add_k {a b c d : K} (h1 : a ≤ₖ b) (h2 : c ≤ₖ d) : (a +ₖ c) ≤ₖ (b +ₖ d) :=
  OrderedField.le_trans _ _ _ (add_le_add_right_k h1) (OrderedField.add_le_add_left c d b h2)

theorem sub_nonneg_of_le_k {a b : K} (h : a ≤ₖ b) : CommRing.zero ≤ₖ rsub b a := by
  have h1 := add_le_add_right_k (c := -ₖ a) h
  rw [CommRing.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg_k {a b : K} (h : CommRing.zero ≤ₖ rsub b a) : a ≤ₖ b := by
  have h1 := add_le_add_right_k (c := a) h
  unfold rsub at h1
  rw [CommRing.zero_add, CommRing.add_assoc, neg_add_r, add_zero_r] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left_k {a b c : K} (hc : CommRing.zero ≤ₖ c) (hab : a ≤ₖ b) :
    (c *ₖ a) ≤ₖ (c *ₖ b) := by
  apply le_of_sub_nonneg_k
  rw [← mul_rsub_r]
  exact OrderedField.mul_nonneg c (rsub b a) hc (sub_nonneg_of_le_k hab)

theorem mul_le_mul_of_nonneg_right_k {a b c : K} (hc : CommRing.zero ≤ₖ c) (hab : a ≤ₖ b) :
    (a *ₖ c) ≤ₖ (b *ₖ c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left_k hc hab

theorem inv_pos_of_pos_k {a : K} (ha : CommRing.zero <ₖ a) :
    CommRing.zero <ₖ OrderedField.inv a := by
  have hne : a ≠ CommRing.zero := ((OrderedField.lt_iff _ _).mp ha).2.symm
  rcases OrderedField.le_total CommRing.zero (OrderedField.inv a) with hle | hge
  · rw [OrderedField.lt_iff]
    refine ⟨hle, ?_⟩
    intro heq
    have h1 := OrderedField.mul_inv a hne
    rw [← heq, mul_zero_r] at h1
    exact IntegralDomain.one_ne_zero h1.symm
  · exfalso
    have hneg : CommRing.zero ≤ₖ (-ₖ OrderedField.inv a) := by
      have h := sub_nonneg_of_le_k hge
      unfold rsub at h
      rw [CommRing.zero_add] at h
      exact h
    have hm := OrderedField.mul_nonneg a (-ₖ OrderedField.inv a) ((OrderedField.lt_iff _ _).mp ha).1 hneg
    rw [mul_neg_r, OrderedField.mul_inv a hne] at hm
    have h10 := le_of_sub_nonneg_k (a := (CommRing.one : K)) (b := CommRing.zero) (by
      unfold rsub; rw [CommRing.zero_add]; exact hm)
    have h01 := ((OrderedField.lt_iff _ _).mp (OrderedField.zero_lt_one (K := K)))
    exact h01.2 (OrderedField.le_antisymm _ _ h01.1 h10)

/-- Theorem 7.1(a): Exact algebraic Poisson-kernel denominator bounds:
    For 0 <= r and -1 <= c <= 1, (1 - r)^2 <= 1 - 2rc + r^2 <= (1 + r)^2. -/
theorem poisson_denom_bounds (r c : K)
    (hr : CommRing.zero ≤ₖ r)
    (hc_lo : (-ₖ CommRing.one) ≤ₖ c)
    (hc_hi : c ≤ₖ CommRing.one) :
    let two := (CommRing.one : K) +ₖ CommRing.one
    let denom := rsub (CommRing.one +ₖ (r *ₖ r)) (two *ₖ (r *ₖ c))
    ((rsub CommRing.one r) *ₖ (rsub CommRing.one r)) ≤ₖ denom ∧
    denom ≤ₖ ((CommRing.one +ₖ r) *ₖ (CommRing.one +ₖ r)) := by
  intro two denom
  have h2_nonneg : CommRing.zero ≤ₖ two := by
    have h01 := ((OrderedField.lt_iff _ _).mp (OrderedField.zero_lt_one (K := K))).1
    have h := add_le_add_k h01 h01
    rw [CommRing.zero_add] at h
    exact h
  have h2r_nonneg : CommRing.zero ≤ₖ (two *ₖ r) := OrderedField.mul_nonneg two r h2_nonneg hr
  have h1mc : CommRing.zero ≤ₖ rsub CommRing.one c := sub_nonneg_of_le_k hc_hi
  have h1pc : CommRing.zero ≤ₖ (CommRing.one +ₖ c) := by
    have h := add_le_add_right_k (c := CommRing.one) hc_lo
    rw [neg_add_r, CommRing.add_comm c CommRing.one] at h
    exact h
  have hsq_minus : (rsub CommRing.one r) *ₖ (rsub CommRing.one r) =
      rsub (CommRing.one +ₖ (r *ₖ r)) (two *ₖ r) := by
    unfold rsub two
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r,
      mul_neg_r, neg_mul_r, neg_neg_r, neg_add_distrib_r]
    rw [CommRing.add_comm (-ₖ r) (r *ₖ r), add_swap4 CommRing.one (-ₖ r) (r *ₖ r) (-ₖ r)]
  have hsq_plus : (CommRing.one +ₖ r) *ₖ (CommRing.one +ₖ r) =
      (CommRing.one +ₖ (r *ₖ r)) +ₖ (two *ₖ r) := by
    unfold two
    simp only [CommRing.left_distrib, right_distrib_r, CommRing.one_mul, mul_one_r]
    rw [CommRing.add_comm r (r *ₖ r), add_swap4 CommRing.one r (r *ₖ r) r]
  constructor
  · apply le_of_sub_nonneg_k
    have hdiff : rsub denom ((rsub CommRing.one r) *ₖ (rsub CommRing.one r)) =
        (two *ₖ r) *ₖ rsub CommRing.one c := by
      rw [hsq_minus]
      unfold denom rsub
      rw [neg_add_distrib_r, neg_neg_r, CommRing.left_distrib, mul_one_r, mul_neg_r,
          CommRing.mul_assoc two r c,
          add_swap4 (CommRing.one +ₖ r *ₖ r) (-ₖ (two *ₖ (r *ₖ c))) (-ₖ (CommRing.one +ₖ r *ₖ r)) (two *ₖ r),
          CommRing.add_neg, CommRing.zero_add, CommRing.add_comm]
    rw [hdiff]
    exact OrderedField.mul_nonneg _ _ h2r_nonneg h1mc
  · apply le_of_sub_nonneg_k
    have hdiff : rsub ((CommRing.one +ₖ r) *ₖ (CommRing.one +ₖ r)) denom =
        (two *ₖ r) *ₖ (CommRing.one +ₖ c) := by
      rw [hsq_plus]
      unfold denom rsub
      rw [neg_add_distrib_r, neg_neg_r, CommRing.left_distrib, mul_one_r,
          CommRing.mul_assoc two r c,
          add_swap4 (CommRing.one +ₖ r *ₖ r) (two *ₖ r) (-ₖ (CommRing.one +ₖ r *ₖ r)) (two *ₖ (r *ₖ c)),
          CommRing.add_neg, CommRing.zero_add]
    rw [hdiff]
    exact OrderedField.mul_nonneg _ _ h2r_nonneg h1pc

/-- Theorem 7.1(b): Exact reciprocal Poisson-kernel identity:
    ((1 - r)/(1 + r)) * ((1 + r)/(1 - r)) = 1. -/
theorem poisson_min_max_reciprocal (r : K)
    (h1mr : rsub CommRing.one r ≠ CommRing.zero)
    (h1pr : (CommRing.one +ₖ r) ≠ CommRing.zero) :
    let x := rsub CommRing.one r *ₖ OrderedField.inv (CommRing.one +ₖ r)
    let y := (CommRing.one +ₖ r) *ₖ OrderedField.inv (rsub CommRing.one r)
    x *ₖ y = CommRing.one := by
  intro x y
  simp only [x, y]
  rw [mul_swap4 (rsub CommRing.one r) (OrderedField.inv (CommRing.one +ₖ r))
                (CommRing.one +ₖ r) (OrderedField.inv (rsub CommRing.one r)),
      CommRing.mul_comm (rsub CommRing.one r) (CommRing.one +ₖ r),
      mul_swap4 (CommRing.one +ₖ r) (rsub CommRing.one r)
                (OrderedField.inv (CommRing.one +ₖ r)) (OrderedField.inv (rsub CommRing.one r)),
      OrderedField.mul_inv _ h1pr, OrderedField.mul_inv _ h1mr, CommRing.one_mul]

/-- Sum and Nat-embedding in K for finite-sum pigeonhole (Theorem 7.1(c)). -/
def natCastK : Nat → K
  | 0 => CommRing.zero
  | n + 1 => natCastK n +ₖ CommRing.one

def listSumK : List K → K
  | [] => CommRing.zero
  | x :: xs => x +ₖ listSumK xs

theorem natCastK_nonneg (n : Nat) : (CommRing.zero : K) ≤ₖ natCastK n := by
  induction n with
  | zero => exact OrderedField.le_refl _
  | succ m ihm =>
    simp only [natCastK]
    have h01 := ((OrderedField.lt_iff _ _).mp (OrderedField.zero_lt_one (K := K))).1
    have h := add_le_add_k ihm h01
    rw [CommRing.zero_add] at h
    exact h

theorem exists_min_le_avg_k :
    ∀ (xs : List K), xs ≠ [] →
      ∃ m ∈ xs, natCastK xs.length *ₖ m ≤ₖ listSumK xs := by
  intro xs hne
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, by simp, ?_⟩
      simp [natCastK, listSumK, CommRing.zero_add, add_zero_r, CommRing.one_mul]
      exact OrderedField.le_refl a
    | cons b bs =>
      have hrest_ne : (b :: bs) ≠ [] := by simp
      rcases ih hrest_ne with ⟨m, hm_mem, hm_le⟩
      rcases OrderedField.le_total a m with ham | hma
      · refine ⟨a, by simp, ?_⟩
        simp only [List.length_cons, natCastK, listSumK]
        have hlen_nonneg : (CommRing.zero : K) ≤ₖ natCastK (bs.length + 1) := natCastK_nonneg _
        have h1 : natCastK (bs.length + 1) *ₖ a ≤ₖ natCastK (bs.length + 1) *ₖ m :=
          mul_le_mul_of_nonneg_left_k hlen_nonneg ham
        have h2 : natCastK (bs.length + 1) *ₖ a ≤ₖ listSumK (b :: bs) :=
          OrderedField.le_trans _ _ _ h1 hm_le
        rw [right_distrib_r, CommRing.one_mul, CommRing.add_comm _ a]
        exact OrderedField.add_le_add_left _ _ a h2
      · refine ⟨m, by simp [hm_mem], ?_⟩
        simp only [List.length_cons, natCastK, listSumK]
        rw [right_distrib_r, CommRing.one_mul, CommRing.add_comm _ m]
        exact add_le_add_k hma hm_le

/-- Theorem 7.1(c) (Delay-Price Pigeonhole Core):
    For any nonempty list of positive numbers x_1, ..., x_S (where x_k = (1-r_k)/(1+r_k)),
    if L * (sum_k x_k) <= B with L > 0 and B > 0, then there exists k* such that
      L * S / B <= 1 / x_{k*}. -/
theorem delay_price_pigeonhole_core
    (xs : List K) (L B : K)
    (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, CommRing.zero <ₖ x)
    (hL : CommRing.zero <ₖ L)
    (hB : CommRing.zero <ₖ B)
    (hbound : L *ₖ listSumK xs ≤ₖ B) :
    ∃ x ∈ xs, (L *ₖ natCastK xs.length) *ₖ OrderedField.inv B ≤ₖ OrderedField.inv x := by
  rcases exists_min_le_avg_k xs hne with ⟨x, hx_mem, hx_avg⟩
  refine ⟨x, hx_mem, ?_⟩
  have hx_pos : CommRing.zero <ₖ x := hpos x hx_mem
  have hL_nonneg : CommRing.zero ≤ₖ L := ((OrderedField.lt_iff _ _).mp hL).1
  have h1 : L *ₖ (natCastK xs.length *ₖ x) ≤ₖ B :=
    OrderedField.le_trans _ _ _ (mul_le_mul_of_nonneg_left_k hL_nonneg hx_avg) hbound
  have hinvB_pos : CommRing.zero ≤ₖ OrderedField.inv B :=
    ((OrderedField.lt_iff _ _).mp (inv_pos_of_pos_k hB)).1
  have hinvx_pos : CommRing.zero ≤ₖ OrderedField.inv x :=
    ((OrderedField.lt_iff _ _).mp (inv_pos_of_pos_k hx_pos)).1
  have hinv_prod : CommRing.zero ≤ₖ (OrderedField.inv B *ₖ OrderedField.inv x) :=
    OrderedField.mul_nonneg _ _ hinvB_pos hinvx_pos
  have h2 := mul_le_mul_of_nonneg_right_k hinv_prod h1
  have hBne : B ≠ CommRing.zero := ((OrderedField.lt_iff _ _).mp hB).2.symm
  have hxne : x ≠ CommRing.zero := ((OrderedField.lt_iff _ _).mp hx_pos).2.symm
  have hLHS :
      (L *ₖ (natCastK xs.length *ₖ x)) *ₖ (OrderedField.inv B *ₖ OrderedField.inv x) =
      (L *ₖ natCastK xs.length) *ₖ OrderedField.inv B := by
    rw [← CommRing.mul_assoc L (natCastK xs.length) x,
        mul_swap4 (L *ₖ natCastK xs.length) x (OrderedField.inv B) (OrderedField.inv x),
        OrderedField.mul_inv x hxne, mul_one_r]
  have hRHS : B *ₖ (OrderedField.inv B *ₖ OrderedField.inv x) = OrderedField.inv x := by
    rw [← CommRing.mul_assoc, OrderedField.mul_inv B hBne, CommRing.one_mul]
  rw [hLHS, hRHS] at h2
  exact h2

end DelayPriceAlgebra

end PassiveQuantumFilter
