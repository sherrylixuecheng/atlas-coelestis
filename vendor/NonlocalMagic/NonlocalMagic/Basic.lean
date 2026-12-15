-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# NonlocalMagic.Basic

Zero-Mathlib core definitions and algebraic lemmas for `nonlocal-magic-spectral-frontier`:
- Exact finite sums (`sumRange`, `sumRangeInt`) and monotonicity/linearity/scaling identities.
- Exact natural-number bit & XOR (`Nat.xor`) algebra: boundedness (`a < 2^n → b < 2^n → a ^^^ b < 2^n`),
  self-inverse, high/low bit-slice decomposition at `2^t`, and bijective affine shifts.
-/

namespace NonlocalMagic

/-! ## Finite sums over `[0, n)` -/

@[expose] public def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

public theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

public theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

public theorem sumRange_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

public theorem sumRange_mono (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

public theorem sumRange_mono_bound {m n : Nat} (hmn : m ≤ n) (f : Nat → Nat) :
    sumRange m f ≤ sumRange n f := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [sumRange]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

public theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

public theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

public theorem sumRange_mul_right (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.add_mul]

public theorem sumRange_const (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

public theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ, sumRange, ih, sumRange]
    omega

public theorem sumRange_mul (q d : Nat) (f : Nat → Nat) :
    sumRange (q * d) f = sumRange q (fun hi => sumRange d (fun lo => f (hi * d + lo))) := by
  induction q with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.succ_mul, sumRange_split, ih, sumRange]

public theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumRange, ← ih]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

public theorem sumRange_two_mul (n : Nat) (f : Nat → Nat) :
    sumRange (2 * n) f = sumRange n (fun i => f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, sumRange, sumRange, ih, sumRange]
    omega

/-! ## Exact Bit & XOR (`Nat.xor`) Algebra -/

public theorem xor_comm' (a b : Nat) : a ^^^ b = b ^^^ a := Nat.xor_comm a b

public theorem xor_assoc' (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  Nat.xor_assoc a b c

public theorem xor_self' (a : Nat) : a ^^^ a = 0 := Nat.xor_self a

public theorem xor_zero' (a : Nat) : a ^^^ 0 = a := Nat.xor_zero a

public theorem zero_xor' (a : Nat) : 0 ^^^ a = a := Nat.zero_xor a

public theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

public theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

public theorem xor_lt_pow2 {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

public theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

public theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h0 : (a ^^^ b).testBit 0 = ((a % 2) ^^^ (b % 2)).testBit 0 := by
    simp [Nat.testBit_zero]
  have hl : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hr : (a % 2) ^^^ (b % 2) < 2 :=
    Nat.xor_lt_two_pow (n := 1) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hlt1 : ∀ x, x < 2 → x = if x.testBit 0 then 1 else 0 := by
    intro x hx
    match x with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  rw [hlt1 _ hl, hlt1 _ hr]
  have ht : ((a ^^^ b) % 2).testBit 0 = (a ^^^ b).testBit 0 := by
    simp [Nat.testBit_zero]
  rw [ht, h0]

public theorem xor_mul_two_add (q1 q2 : Nat) {r1 r2 : Nat} (hr1 : r1 < 2) (hr2 : r2 < 2) :
    (2 * q1 + r1) ^^^ (2 * q2 + r2) = 2 * (q1 ^^^ q2) + (r1 ^^^ r2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_zero]
    have h1 : (2 * q1 + r1) % 2 = r1 := by omega
    have h2 : (2 * q2 + r2) % 2 = r2 := by omega
    have hr12 : r1 ^^^ r2 < 2 := Nat.xor_lt_two_pow (n := 1) hr1 hr2
    have h3 : (2 * (q1 ^^^ q2) + (r1 ^^^ r2)) % 2 = r1 ^^^ r2 := by omega
    rw [h1, h2, h3]
    match r1, r2 with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  | succ k =>
    have hdiv : ∀ x, x.testBit (k + 1) = (x / 2).testBit k := fun x => by
      simp [Nat.testBit_div_two]
    rw [Nat.testBit_xor, hdiv, hdiv, hdiv]
    have d1 : (2 * q1 + r1) / 2 = q1 := by omega
    have d2 : (2 * q2 + r2) / 2 = q2 := by omega
    have hr12 : r1 ^^^ r2 < 2 := Nat.xor_lt_two_pow (n := 1) hr1 hr2
    have d3 : (2 * (q1 ^^^ q2) + (r1 ^^^ r2)) / 2 = q1 ^^^ q2 := by omega
    rw [d1, d2, d3, Nat.testBit_xor]

public theorem xor_mul_pow2_add (t q1 q2 : Nat) {r1 r2 : Nat}
    (hr1 : r1 < 2 ^ t) (hr2 : r2 < 2 ^ t) :
    (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) = (q1 ^^^ q2) * 2 ^ t + (r1 ^^^ r2) := by
  induction t generalizing q1 q2 r1 r2 with
  | zero =>
    have h1 : r1 = 0 := by omega
    have h2 : r2 = 0 := by omega
    subst h1; subst h2
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hr1' : r1 / 2 < 2 ^ k := by omega
    have hr2' : r2 / 2 < 2 ^ k := by omega
    have hmod1 : r1 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hmod2 : r2 % 2 < 2 := Nat.mod_lt _ (by decide)
    have e1 : q1 * 2 ^ (k + 1) + r1 = 2 * (q1 * 2 ^ k + r1 / 2) + r1 % 2 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q1 2, Nat.mul_assoc]
      omega
    have e2 : q2 * 2 ^ (k + 1) + r2 = 2 * (q2 * 2 ^ k + r2 / 2) + r2 % 2 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q2 2, Nat.mul_assoc]
      omega
    rw [e1, e2, xor_mul_two_add _ _ hmod1 hmod2, ih _ _ hr1' hr2']
    have er : r1 ^^^ r2 = 2 * ((r1 / 2) ^^^ (r2 / 2)) + ((r1 % 2) ^^^ (r2 % 2)) := by
      have s1 : r1 = 2 * (r1 / 2) + r1 % 2 := by omega
      have s2 : r2 = 2 * (r2 / 2) + r2 % 2 := by omega
      conv => lhs; rw [s1, s2]
      exact xor_mul_two_add _ _ hmod1 hmod2
    rw [er, hpow, ← Nat.mul_assoc, Nat.mul_comm (q1 ^^^ q2) 2, Nat.mul_assoc]
    omega

public theorem xor_lt_mul_pow2_iff {t q r : Nat} (hr : r < 2 ^ t) (Q : Nat) :
    q * 2 ^ t + r < Q * 2 ^ t ↔ q < Q := by
  constructor
  · intro h
    match Nat.lt_or_ge q Q with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
      have : Q * 2 ^ t ≤ q * 2 ^ t := Nat.mul_le_mul_right _ hge
      omega
  · intro h
    have hle : q + 1 ≤ Q := h
    have : (q + 1) * 2 ^ t ≤ Q * 2 ^ t := Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Bijective reindexing of `sumRange (2^n)` under `x ↦ x ^^^ c` (when `c < 2^n`). -/
public theorem sumRange_xor_shift (n c : Nat) (hc : c < 2 ^ n) (f : Nat → Nat) :
    sumRange (2 ^ n) (fun x => f (x ^^^ c)) = sumRange (2 ^ n) f := by
  induction n generalizing c f with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp [sumRange]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, sumRange_two_mul, sumRange_two_mul]
    have hcdiv : c / 2 < 2 ^ k := by omega
    have hcmod : c % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcsplit : c = 2 * (c / 2) + c % 2 := by omega
    have h0 : ∀ i, i < 2 ^ k →
        f ((2 * i) ^^^ c) + f ((2 * i + 1) ^^^ c) =
          f (2 * (i ^^^ (c / 2))) + f (2 * (i ^^^ (c / 2)) + 1) := by
      intro i _
      have t0 : (2 * i) ^^^ c = 2 * (i ^^^ (c / 2)) + (0 ^^^ (c % 2)) := by
        have h2i : 2 * i = 2 * i + 0 := by omega
        conv => lhs; rw [h2i, hcsplit]
        exact xor_mul_two_add i (c / 2) (by decide) hcmod
      have t1 : (2 * i + 1) ^^^ c = 2 * (i ^^^ (c / 2)) + (1 ^^^ (c % 2)) := by
        conv => lhs; rw [hcsplit]
        exact xor_mul_two_add i (c / 2) (by decide) hcmod
      rw [t0, t1]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcmod) with hlt | heq
      · have hm0 : c % 2 = 0 := by omega
        rw [hm0]
        have x00 : (0 : Nat) ^^^ 0 = 0 := rfl
        have x10 : (1 : Nat) ^^^ 0 = 1 := rfl
        rw [x00, x10, Nat.add_zero]
      · rw [heq]
        have x01 : (0 : Nat) ^^^ 1 = 1 := rfl
        have x11 : (1 : Nat) ^^^ 1 = 0 := rfl
        rw [x01, x11]
        simp only [Nat.add_zero]
        exact Nat.add_comm _ _
    rw [sumRange_congr (2 ^ k) _ _ h0]
    exact ih (c / 2) hcdiv (fun j => f (2 * j) + f (2 * j + 1))

/-! ## Exact Integer Finite Sums -/

@[expose] public def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

public theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i + g i) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, ih]
    omega

public theorem sumRangeInt_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumRangeInt n (fun i => c * f i) = c * sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih, Int.mul_add]

public theorem sumRangeInt_le (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i ≤ g i) : sumRangeInt n f ≤ sumRangeInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRangeInt]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

public theorem sumRangeInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRangeInt m (fun i => sumRangeInt n (fun j => f i j)) =
      sumRangeInt n (fun j => sumRangeInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRangeInt]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumRangeInt, ← ih]
      rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih, ← sumRangeInt_add]

public theorem sumRangeInt_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRangeInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRangeInt]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

end NonlocalMagic
