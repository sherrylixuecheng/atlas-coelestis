namespace HodgeVol3

structure Vec6 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  deriving DecidableEq

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def zeroVec6 : Vec6 :=
  { v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0, v5 := 0 }

def neg6 (v : Vec6) : Vec6 :=
  { v0 := -v.v0, v1 := -v.v1, v2 := -v.v2,
    v3 := -v.v3, v4 := -v.v4, v5 := -v.v5 }

def dot6 (u v : Vec6) : Int :=
  u.v0 * v.v0 + u.v1 * v.v1 + u.v2 * v.v2 +
  u.v3 * v.v3 + u.v4 * v.v4 + u.v5 * v.v5

def add6 (u v : Vec6) : Vec6 :=
  { v0 := u.v0 + v.v0, v1 := u.v1 + v.v1, v2 := u.v2 + v.v2,
    v3 := u.v3 + v.v3, v4 := u.v4 + v.v4, v5 := u.v5 + v.v5 }

def sub6 (u v : Vec6) : Vec6 :=
  { v0 := u.v0 - v.v0, v1 := u.v1 - v.v1, v2 := u.v2 - v.v2,
    v3 := u.v3 - v.v3, v4 := u.v4 - v.v4, v5 := u.v5 - v.v5 }

def gAdd (z w : GaussInt) : GaussInt := { re := z.re + w.re, im := z.im + w.im }
def gSub (z w : GaussInt) : GaussInt := { re := z.re - w.re, im := z.im - w.im }
def gMul (z w : GaussInt) : GaussInt :=
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }
def gConj (z : GaussInt) : GaussInt := { re := z.re, im := -z.im }
def gNormSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

theorem AlgHelpers.int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [<- Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem AlgHelpers.vec6_eq {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    Vec6.mk a0 a1 a2 a3 a4 a5 = Vec6.mk b0 b1 b2 b3 b4 b5 := by
  subst h0 h1 h2 h3 h4 h5
  rfl

theorem AlgHelpers.gaussInt_eq {a0 a1 b0 b1 : Int} (h0 : a0 = b0) (h1 : a1 = b1) :
    GaussInt.mk a0 a1 = GaussInt.mk b0 b1 := by
  subst h0 h1
  rfl

theorem AlgHelpers.gaussInt_conj_mul_eq_normSq (z : GaussInt) :
    gMul (gConj z) z = { re := gNormSq z, im := 0 } := by
  cases z with
  | mk r i =>
      dsimp [gMul, gConj, gNormSq]
      have hcomm : i * r = r * i := Int.mul_comm i r
      simp only [Int.neg_mul]
      apply AlgHelpers.gaussInt_eq <;> omega

theorem AlgHelpers.int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      have h : (0 : Int) ≤ ((n * n : Nat) : Int) := by omega
      exact h
  | negSucc n =>
      have h : (0 : Int) ≤ (((n + 1) * (n + 1) : Nat) : Int) := by omega
      exact h

theorem AlgHelpers.int_sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
          change Int.ofNat (Nat.succ ((k + 1) * k + k)) = Int.ofNat 0 at h
          cases h
  | negSucc n =>
      change Int.ofNat (Nat.succ ((n + 1) * n + n)) = Int.ofNat 0 at h
      cases h

theorem AlgHelpers.sum2_sq_nonneg (a b : Int) : 0 ≤ a * a + b * b := by
  have ha := AlgHelpers.int_sq_nonneg a
  have hb := AlgHelpers.int_sq_nonneg b
  omega

theorem AlgHelpers.sum2_sq_eq_zero_iff (a b : Int) :
    a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha := AlgHelpers.int_sq_nonneg a
    have hb := AlgHelpers.int_sq_nonneg b
    have ha0 : a * a = 0 := by omega
    have hb0 : b * b = 0 := by omega
    exact ⟨AlgHelpers.int_sq_eq_zero a ha0, AlgHelpers.int_sq_eq_zero b hb0⟩
  · intro ⟨ha, hb⟩
    subst ha hb
    rfl

theorem AlgHelpers.dot6_sq_nonneg (v : Vec6) : 0 ≤ dot6 v v := by
  cases v with
  | mk v0 v1 v2 v3 v4 v5 =>
      dsimp [dot6]
      have h0 := AlgHelpers.int_sq_nonneg v0
      have h1 := AlgHelpers.int_sq_nonneg v1
      have h2 := AlgHelpers.int_sq_nonneg v2
      have h3 := AlgHelpers.int_sq_nonneg v3
      have h4 := AlgHelpers.int_sq_nonneg v4
      have h5 := AlgHelpers.int_sq_nonneg v5
      omega

theorem AlgHelpers.dot6_sq_eq_zero_iff (v : Vec6) :
    dot6 v v = 0 ↔ v = zeroVec6 := by
  constructor
  · intro h
    cases v with
    | mk v0 v1 v2 v3 v4 v5 =>
        dsimp [dot6] at h
        have h0 := AlgHelpers.int_sq_nonneg v0
        have h1 := AlgHelpers.int_sq_nonneg v1
        have h2 := AlgHelpers.int_sq_nonneg v2
        have h3 := AlgHelpers.int_sq_nonneg v3
        have h4 := AlgHelpers.int_sq_nonneg v4
        have h5 := AlgHelpers.int_sq_nonneg v5
        have z0 := AlgHelpers.int_sq_eq_zero v0 (by omega)
        have z1 := AlgHelpers.int_sq_eq_zero v1 (by omega)
        have z2 := AlgHelpers.int_sq_eq_zero v2 (by omega)
        have z3 := AlgHelpers.int_sq_eq_zero v3 (by omega)
        have z4 := AlgHelpers.int_sq_eq_zero v4 (by omega)
        have z5 := AlgHelpers.int_sq_eq_zero v5 (by omega)
        dsimp [zeroVec6]
        exact AlgHelpers.vec6_eq z0 z1 z2 z3 z4 z5
  · intro h
    subst h
    rfl

end HodgeVol3
