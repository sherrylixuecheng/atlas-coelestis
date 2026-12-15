/-
  OrderedFieldAndProb.lean
  Standalone zero-Mathlib ordered-field & exact finite probability foundations
  for ARR-2026-6TNWJANDFS91097E (v2).
  Uses Lean 4.36.0 core `Lean.Grind.Field` and `Lean.Grind.OrderedRing`.
-/

import Init.Grind

namespace EfronSteinPolymerB6

open Lean.Grind

/-- Natural number cast into any `Semiring K` via repeated addition of `1`. -/
def natToField {K : Type} [Field K] : Nat → K
  | 0 => 0
  | n + 1 => natToField n + 1

/-- Archimedean property for an ordered field (needed for unboundedness theorems). -/
class ArchimedeanField (K : Type) [Field K] [LE K] where
  arch : ∀ x : K, ∃ n : Nat, x ≤ natToField n

/-- Bundle of ordered-field typeclasses for concise theorem signatures. -/
class OrdFieldEnv (K : Type) extends Field K, LE K, LT K where
  lawfulLT : Std.LawfulOrderLT K
  linearOrder : Std.IsLinearOrder K
  orderedRing : OrderedRing K

attribute [instance] OrdFieldEnv.lawfulLT OrdFieldEnv.linearOrder OrdFieldEnv.orderedRing

section OrderedFieldHelpers

variable {K : Type} [OrdFieldEnv K]

theorem natToField_nonneg : ∀ n : Nat, (0 : K) ≤ natToField n
  | 0 => by simp only [natToField]; grind
  | n + 1 => by
    simp only [natToField]
    have ih := natToField_nonneg n
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind

theorem natToField_pos {n : Nat} (hn : 0 < n) : (0 : K) < natToField n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [natToField]
    have hk := natToField_nonneg (K := K) k
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind

theorem sq_nonneg (x : K) : (0 : K) ≤ x * x := by
  rcases Std.IsLinearOrder.le_total (0 : K) x with h | h
  · exact OrderedRing.mul_nonneg h h
  · have hm : (0 : K) ≤ -x := by grind
    have h2 := OrderedRing.mul_nonneg hm hm
    grind

theorem mul_nonneg_of {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

theorem mul_pos_of {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b :=
  OrderedRing.mul_pos ha hb

theorem zero_lt_one_k : (0 : K) < (1 : K) := OrderedRing.zero_lt_one

theorem zero_lt_two_k : (0 : K) < (2 : K) := by
  have h1 : (0 : K) < 1 := zero_lt_one_k
  grind

theorem zero_lt_four_k : (0 : K) < (4 : K) := by
  have h1 : (0 : K) < 1 := zero_lt_one_k
  grind

theorem inv_pos_of_pos {a : K} (ha : (0 : K) < a) : (0 : K) < (1 : K) / a := by
  rcases Std.IsLinearOrder.le_total (1 / a) 0 with hle | hge
  · have hne : a ≠ 0 := by grind
    have hmul : (0 : K) ≤ a * (-(1 / a)) := OrderedRing.mul_nonneg (by grind) (by grind)
    have hprod : a * (1 / a) = 1 := by grind
    have h1 : (0 : K) < (1 : K) := zero_lt_one_k
    grind
  · have hne : (1 / a) ≠ 0 := by
      intro hz
      have ha0 : a ≠ 0 := by grind
      have hprod : a * (1 / a) = 1 := by grind
      have h1 : (0 : K) < (1 : K) := zero_lt_one_k
      grind
    grind

theorem div_nonneg_of {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) : (0 : K) ≤ a / b := by
  have hinv : (0 : K) ≤ 1 / b := by
    have := inv_pos_of_pos hb; grind
  have hm := OrderedRing.mul_nonneg ha hinv
  have heq : a / b = a * (1 / b) := by grind
  rw [heq]; exact hm

theorem div_pos_of {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a / b := by
  have hinv := inv_pos_of_pos hb
  have hm := OrderedRing.mul_pos ha hinv
  have heq : a / b = a * (1 / b) := by grind
  rw [heq]; exact hm

theorem div_le_div_of_pos {a b c : K} (hab : a ≤ b) (hc : (0 : K) < c) : a / c ≤ b / c := by
  have hdiff : (0 : K) ≤ (b - a) / c := div_nonneg_of (by grind) hc
  have hne : c ≠ 0 := by grind
  grind

theorem mul_le_mul_left_nonneg {a b c : K} (hc : (0 : K) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hd : (0 : K) ≤ c * (b - a) := OrderedRing.mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_right_nonneg {a b c : K} (hc : (0 : K) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have hd : (0 : K) ≤ (b - a) * c := OrderedRing.mul_nonneg (by grind) hc
  grind

theorem le_div_iff_mul_le {a b c : K} (hc : (0 : K) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ c) h
    have h2 : (b / c) * c = b := by grind
    rw [h2] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_pos h hc
    have h2 : (a * c) / c = a := by grind
    rw [h2] at h1; exact h1

theorem div_le_iff_le_mul {a b c : K} (hc : (0 : K) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ c) h
    have h2 : (a / c) * c = a := by grind
    rw [h2] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_pos h hc
    have h2 : (b * c) / c = b := by grind
    rw [h2] at h1; exact h1

theorem pow_nonneg {a : K} (ha : (0 : K) ≤ a) : ∀ n : Nat, (0 : K) ≤ a ^ n
  | 0 => by
    have h1 : (0 : K) < 1 := zero_lt_one_k
    grind
  | n + 1 => by
    have ih := pow_nonneg ha n
    have hmul := OrderedRing.mul_nonneg ih ha
    grind

theorem pow_pos {a : K} (ha : (0 : K) < a) : ∀ n : Nat, (0 : K) < a ^ n
  | 0 => by
    have h1 : (0 : K) < 1 := zero_lt_one_k
    grind
  | n + 1 => by
    have ih := pow_pos ha n
    have hmul := OrderedRing.mul_pos ih ha
    grind

theorem pow_le_pow_of_le {a b : K} (ha : (0 : K) ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := pow_le_pow_of_le ha hab n
    have hb : (0 : K) ≤ b := by grind
    have h1 := mul_le_mul_right_nonneg ha ih
    have h2 := mul_le_mul_left_nonneg (pow_nonneg hb n) hab
    have h3 : a ^ (n + 1) = a ^ n * a := by grind
    have h4 : b ^ (n + 1) = b ^ n * b := by grind
    rw [h3, h4]
    exact Std.IsPreorder.le_trans _ _ _ h1 h2

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]; grind

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ finSum f := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf (Fin.last k)
    grind

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    grind

theorem finSum_term_le {n : Nat} (g : Fin n → K) (hg : ∀ i, (0 : K) ≤ g i) (i : Fin n) :
    g i ≤ finSum g := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i
    · have hprev := finSum_nonneg (fun r : Fin k => hg r.castSucc)
      grind
    · intro r
      have ihr := ih (fun s => g s.castSucc) (fun s => hg s.castSucc) r
      have hlast := hg (Fin.last k)
      grind

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_two (f : Fin 2 → K) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum]
  have h0 : (0 : K) + f ⟨0, by omega⟩ = f ⟨0, by omega⟩ := by grind
  change ((0 : K) + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ = _
  rw [h0]

/-- Headline Theorem 1: Weighted finite Cauchy-Schwarz inequality. -/
theorem finSum_cauchy_schwarz_sq {n : Nat} (p a b : Fin n → K)
    (hp : ∀ i, (0 : K) ≤ p i) :
    (finSum (fun i => p i * a i * b i)) * (finSum (fun i => p i * a i * b i)) ≤
      finSum (fun i => p i * (a i * a i)) * finSum (fun i => p i * (b i * b i)) := by
  let A := finSum (fun i => p i * (a i * a i))
  let B := finSum (fun i => p i * a i * b i)
  let C := finSum (fun i => p i * (b i * b i))
  change B * B ≤ A * C
  have hA : (0 : K) ≤ A := finSum_nonneg (fun i => mul_nonneg_of (hp i) (sq_nonneg (a i)))
  have hC : (0 : K) ≤ C := finSum_nonneg (fun i => mul_nonneg_of (hp i) (sq_nonneg (b i)))
  have hquad : ∀ t : K, (0 : K) ≤ A * (t * t) + (2 * B) * t + C := by
    intro t
    have hnonneg : (0 : K) ≤ finSum (fun i => p i * ((a i * t + b i) * (a i * t + b i))) :=
      finSum_nonneg (fun i => mul_nonneg_of (hp i) (sq_nonneg (a i * t + b i)))
    have hexp : finSum (fun i => p i * ((a i * t + b i) * (a i * t + b i))) =
        A * (t * t) + (2 * B) * t + C := by
      have h1 : finSum (fun i => p i * ((a i * t + b i) * (a i * t + b i))) =
          finSum (fun i => (p i * (a i * a i)) * (t * t) + ((p i * a i * b i) * (2 * t) + p i * (b i * b i))) :=
        finSum_congr (fun i => by grind)
      rw [h1, finSum_add, finSum_add, finSum_mul_right, finSum_mul_right]
      change A * (t * t) + (B * (2 * t) + C) = A * (t * t) + 2 * B * t + C
      grind
    rw [hexp] at hnonneg
    exact hnonneg
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_cases hBz : B = 0
      · exact hBz
      · exfalso
        have ht := hquad (-(C + 1) / (2 * B))
        rw [hA0] at ht
        have h2B : 2 * B ≠ 0 := by
          have h2 : (0 : K) < 2 := zero_lt_two_k
          grind
        have hsimp : (2 * B) * (-(C + 1) / (2 * B)) = -(C + 1) := by grind
        have h1 : (0 : K) < 1 := zero_lt_one_k
        grind
    rw [hA0, hB0]; grind
  · have hne : A ≠ 0 := hA0
    have ht := hquad (-B / A)
    have hmul := mul_le_mul_left_nonneg hA ht
    have hsimp : A * (A * ((-B / A) * (-B / A)) + 2 * B * (-B / A) + C) = A * C - B * B := by
      have h1 : A * (-B / A) = -B := by grind
      calc A * (A * ((-B / A) * (-B / A)) + 2 * B * (-B / A) + C)
          = (A * (-B / A)) * (A * (-B / A)) + 2 * B * (A * (-B / A)) + A * C := by grind
        _ = (-B) * (-B) + 2 * B * (-B) + A * C := by rw [h1]
        _ = A * C - B * B := by grind
    grind

/-- Headline Theorem 2: Weighted finite Jensen inequality for squares. -/
theorem finSum_jensen_sq {n : Nat} (p a : Fin n → K)
    (hp : ∀ i, (0 : K) ≤ p i) (hsum : finSum p = 1) :
    (finSum (fun i => p i * a i)) * (finSum (fun i => p i * a i)) ≤
      finSum (fun i => p i * (a i * a i)) := by
  have hcs := finSum_cauchy_schwarz_sq p a (fun _ => 1) hp
  have h1 : finSum (fun i => p i * a i * 1) = finSum (fun i => p i * a i) :=
    finSum_congr (fun i => by grind)
  have h2 : finSum (fun i => p i * (1 * 1)) = 1 := by
    calc finSum (fun i => p i * (1 * 1)) = finSum p := finSum_congr (fun i => by grind)
      _ = 1 := hsum
  rw [h1, h2] at hcs
  grind

/-- A finite probability distribution on `Fin n` with weights in `K`. -/
structure FinDist (K : Type) [OrdFieldEnv K] (n : Nat) where
  w : Fin n → K
  nonneg : ∀ i, (0 : K) ≤ w i
  sum_one : finSum w = 1

/-- Expectation of an observable `f : Fin n → K` under `μ`. -/
def finExp {n : Nat} (μ : FinDist K n) (f : Fin n → K) : K :=
  finSum (fun i => μ.w i * f i)

/-- Variance of an observable `f : Fin n → K` under `μ`. -/
def finVar {n : Nat} (μ : FinDist K n) (f : Fin n → K) : K :=
  let m := finExp μ f
  finSum (fun i => μ.w i * ((f i - m) * (f i - m)))

/-- Covariance of observables `f, h : Fin n → K` under `μ`. -/
def finCov {n : Nat} (μ : FinDist K n) (f h : Fin n → K) : K :=
  let mf := finExp μ f
  let mh := finExp μ h
  finSum (fun i => μ.w i * (f i - mf) * (h i - mh))

theorem finExp_const {n : Nat} (μ : FinDist K n) (c : K) :
    finExp μ (fun _ => c) = c := by
  simp only [finExp]
  rw [finSum_mul_right, μ.sum_one]
  grind

theorem finExp_add {n : Nat} (μ : FinDist K n) (f g : Fin n → K) :
    finExp μ (fun i => f i + g i) = finExp μ f + finExp μ g := by
  simp only [finExp]
  calc finSum (fun i => μ.w i * (f i + g i))
      = finSum (fun i => μ.w i * f i + μ.w i * g i) := finSum_congr (fun i => by grind)
    _ = finSum (fun i => μ.w i * f i) + finSum (fun i => μ.w i * g i) := finSum_add _ _

theorem finExp_sub {n : Nat} (μ : FinDist K n) (f g : Fin n → K) :
    finExp μ (fun i => f i - g i) = finExp μ f - finExp μ g := by
  simp only [finExp]
  calc finSum (fun i => μ.w i * (f i - g i))
      = finSum (fun i => μ.w i * f i - μ.w i * g i) := finSum_congr (fun i => by grind)
    _ = finSum (fun i => μ.w i * f i) - finSum (fun i => μ.w i * g i) := finSum_sub _ _

theorem finExp_mul_left {n : Nat} (μ : FinDist K n) (c : K) (f : Fin n → K) :
    finExp μ (fun i => c * f i) = c * finExp μ f := by
  simp only [finExp]
  calc finSum (fun i => μ.w i * (c * f i))
      = finSum (fun i => c * (μ.w i * f i)) := finSum_congr (fun i => by grind)
    _ = c * finSum (fun i => μ.w i * f i) := finSum_mul_left _ _

theorem finExp_nonneg {n : Nat} (μ : FinDist K n) {f : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) : (0 : K) ≤ finExp μ f :=
  finSum_nonneg (fun i => mul_nonneg_of (μ.nonneg i) (hf i))

theorem finExp_le {n : Nat} (μ : FinDist K n) {f g : Fin n → K}
    (h : ∀ i, f i ≤ g i) : finExp μ f ≤ finExp μ g :=
  finSum_le_finSum (fun i => mul_le_mul_left_nonneg (μ.nonneg i) (h i))

/-- Headline Theorem 3: Non-negativity of finite variance. -/
theorem finProb_var_nonneg {n : Nat} (μ : FinDist K n) (f : Fin n → K) :
    (0 : K) ≤ finVar μ f :=
  finSum_nonneg (fun i => mul_nonneg_of (μ.nonneg i) (sq_nonneg (f i - finExp μ f)))

/-- Headline Theorem 4: Shift invariance of finite variance. -/
theorem finProb_var_shift_invariant {n : Nat} (μ : FinDist K n) (f : Fin n → K) (c : K) :
    finVar μ (fun i => f i + c) = finVar μ f := by
  simp only [finVar]
  have hm : finExp μ (fun i => f i + c) = finExp μ f + c := by
    rw [finExp_add, finExp_const]
  rw [hm]
  exact finSum_congr (fun i => by grind)

/-- Headline Theorem 5: Variance expansion `Var(f) = E[f^2] - E[f]^2`. -/
theorem finProb_var_expand {n : Nat} (μ : FinDist K n) (f : Fin n → K) :
    finVar μ f = finExp μ (fun i => f i * f i) - finExp μ f * finExp μ f := by
  let m := finExp μ f
  change finSum (fun i => μ.w i * ((f i - m) * (f i - m))) =
    finExp μ (fun i => f i * f i) - m * m
  have h1 : finSum (fun i => μ.w i * ((f i - m) * (f i - m))) =
      finSum (fun i => μ.w i * (f i * f i) - ((2 * m) * (μ.w i * f i) - μ.w i * (m * m))) :=
    finSum_congr (fun i => by grind)
  rw [h1, finSum_sub, finSum_sub, finSum_mul_left, finSum_mul_right, μ.sum_one]
  change finExp μ (fun i => f i * f i) - (2 * m * m - 1 * (m * m)) =
    finExp μ (fun i => f i * f i) - m * m
  grind

/-- Headline Theorem 6: Exact independent-copy symmetrization identity for variance. -/
theorem finProb_var_symmetrization {n : Nat} (μ : FinDist K n) (f : Fin n → K) :
    2 * finVar μ f =
      finSum (fun i => finSum (fun j => μ.w i * μ.w j * ((f i - f j) * (f i - f j)))) := by
  rw [finProb_var_expand]
  have hinner : ∀ i : Fin n,
      finSum (fun j => μ.w i * μ.w j * ((f i - f j) * (f i - f j))) =
        μ.w i * (f i * f i) - 2 * (μ.w i * f i) * finExp μ f + μ.w i * finExp μ (fun j => f j * f j) := by
    intro i
    have h1 : finSum (fun j => μ.w i * μ.w j * ((f i - f j) * (f i - f j))) =
        finSum (fun j => (μ.w i * (f i * f i)) * μ.w j -
          (2 * (μ.w i * f i)) * (μ.w j * f j) + μ.w i * (μ.w j * (f j * f j))) :=
      finSum_congr (fun j => by grind)
    rw [h1, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_mul_left, μ.sum_one]
    change μ.w i * (f i * f i) * 1 - 2 * (μ.w i * f i) * finExp μ f +
      μ.w i * finExp μ (fun j => f j * f j) = _
    grind
  rw [finSum_congr hinner, finSum_add, finSum_sub]
  rw [finSum_mul_right (fun i => 2 * (μ.w i * f i)) (finExp μ f)]
  rw [finSum_mul_left (2 : K) (fun i => μ.w i * f i)]
  rw [finSum_mul_right μ.w (finExp μ (fun j => f j * f j)), μ.sum_one]
  change 2 * (finExp μ (fun i => f i * f i) - finExp μ f * finExp μ f) =
    finExp μ (fun i => f i * f i) - 2 * finExp μ f * finExp μ f + 1 * finExp μ (fun j => f j * f j)
  grind

/-- Headline Theorem 7: Covariance Cauchy-Schwarz inequality `Cov(f,h)^2 <= Var(f)*Var(h)`. -/
theorem finProb_cov_cauchy_schwarz_sq {n : Nat} (μ : FinDist K n) (f h : Fin n → K) :
    finCov μ f h * finCov μ f h ≤ finVar μ f * finVar μ h := by
  exact finSum_cauchy_schwarz_sq μ.w (fun i => f i - finExp μ f) (fun i => h i - finExp μ h) μ.nonneg

/-- Headline Theorem 8: Measure-free Popoviciu variance-oscillation inequality.
    For EVERY finite probability distribution μ and EVERY bounded observable m <= f <= M,
    Var_μ(f) <= (1/4) * (M - m)^2. -/
theorem popoviciu_var_le_quarter_osc_sq {n : Nat} (μ : FinDist K n) (f : Fin n → K)
    {m M : K} (hm : ∀ i, m ≤ f i) (hM : ∀ i, f i ≤ M) :
    finVar μ f ≤ ((M - m) * (M - m)) / 4 := by
  let E := finExp μ f
  have hprod_nonneg : (0 : K) ≤ finExp μ (fun i => (M - f i) * (f i - m)) :=
    finExp_nonneg μ (fun i => mul_nonneg_of (by have := hM i; grind) (by have := hm i; grind))
  have hid : finVar μ f + finExp μ (fun i => (M - f i) * (f i - m)) = (M - E) * (E - m) := by
    rw [finProb_var_expand]
    have hexp : finExp μ (fun i => (M - f i) * (f i - m)) =
        (M + m) * E - finExp μ (fun i => f i * f i) - M * m := by
      have h1 : finExp μ (fun i => (M - f i) * (f i - m)) =
          finExp μ (fun i => (M + m) * f i - f i * f i - M * m) := by
        simp only [finExp]
        exact finSum_congr (fun i => by grind)
      rw [h1, finExp_sub, finExp_sub, finExp_mul_left, finExp_const]
    rw [hexp]
    change (finExp μ (fun i => f i * f i) - E * E) +
      ((M + m) * E - finExp μ (fun i => f i * f i) - M * m) = (M - E) * (E - m)
    grind
  have h4pos : (0 : K) < (4 : K) := zero_lt_four_k
  have hsq := sq_nonneg ((M - E) - (E - m))
  have hamgm : 4 * ((M - E) * (E - m)) ≤ (M - m) * (M - m) := by grind
  have hle : 4 * finVar μ f ≤ (M - m) * (M - m) := by grind
  rw [le_div_iff_mul_le h4pos]
  grind

/-- Symmetric two-point Bernoulli distribution Ber(1/2) on `Fin 2`. -/
def bernoulliHalf (K : Type) [OrdFieldEnv K] : FinDist K 2 where
  w := fun _ => (1 : K) / 2
  nonneg := fun _ => div_nonneg_of (by have := zero_lt_one_k (K := K); grind) zero_lt_two_k
  sum_one := by
    rw [finSum_two]
    have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
    grind

/-- Headline Theorem 9: Exact Bernoulli(1/2) saturation of Popoviciu's inequality. -/
theorem popoviciu_bernoulli_saturation (a b : K) :
    let f : Fin 2 → K := fun i => if i.val = 0 then a else b
    finVar (bernoulliHalf K) f = ((b - a) * (b - a)) / 4 := by
  intro f
  have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
  have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
  have hmean : finExp (bernoulliHalf K) f = (a + b) / 2 := by
    simp only [finExp, bernoulliHalf, f]
    rw [finSum_two]
    grind
  unfold finVar
  rw [hmean]
  simp only [bernoulliHalf, f]
  rw [finSum_two]
  grind

/-- Joint probability distribution on a finite product block `Fin m × Fin n`. -/
structure JointDist (K : Type) [OrdFieldEnv K] (m n : Nat) where
  w : Fin m → Fin n → K
  nonneg : ∀ i j, (0 : K) ≤ w i j
  sum_one : finSum (fun i => finSum (fun j => w i j)) = 1

/-- Marginal distribution on the second block `Fin n`. -/
def JointDist.margB {m n : Nat} (ν : JointDist K m n) : FinDist K n where
  w := fun j => finSum (fun i => ν.w i j)
  nonneg := fun j => finSum_nonneg (fun i => ν.nonneg i j)
  sum_one := by
    rw [← finSum_comm]
    exact ν.sum_one

/-- Joint expectation on `Fin m × Fin n`. -/
def jointExp {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K) : K :=
  finSum (fun i => finSum (fun j => ν.w i j * f i j))

/-- Joint variance on `Fin m × Fin n`. -/
def jointVar {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K) : K :=
  let μ := jointExp ν f
  finSum (fun i => finSum (fun j => ν.w i j * ((f i j - μ) * (f i j - μ))))

open Classical in
/-- Conditional expectation `E[f | Y = j]` (0 on zero-mass fibers). -/
noncomputable def condExpB {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K) (j : Fin n) : K :=
  let pj := ν.margB.w j
  if pj = 0 then 0 else finSum (fun i => ν.w i j * f i j) / pj

/-- Conditional distribution on fiber `Y = j` when `margB j > 0`. -/
def fiberDist {m n : Nat} (ν : JointDist K m n) (j : Fin n) (hp : (0 : K) < ν.margB.w j) :
    FinDist K m where
  w := fun i => ν.w i j / ν.margB.w j
  nonneg := fun i => div_nonneg_of (ν.nonneg i j) hp
  sum_one := by
    have hne : ν.margB.w j ≠ 0 := by grind
    calc finSum (fun i => ν.w i j / ν.margB.w j)
        = finSum (fun i => ν.w i j * (1 / ν.margB.w j)) := finSum_congr (fun i => by grind)
      _ = finSum (fun i => ν.w i j) * (1 / ν.margB.w j) := finSum_mul_right _ _
      _ = ν.margB.w j * (1 / ν.margB.w j) := rfl
      _ = 1 := by grind

open Classical in
/-- Conditional variance `Var(f | Y = j)` (0 on zero-mass fibers). -/
noncomputable def condVarB {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K) (j : Fin n) : K :=
  let pj := ν.margB.w j
  let mj := condExpB ν f j
  if pj = 0 then 0 else finSum (fun i => (ν.w i j / pj) * ((f i j - mj) * (f i j - mj)))

theorem joint_weight_zero_of_marg_zero {m n : Nat} (ν : JointDist K m n)
    {j : Fin n} (h0 : ν.margB.w j = 0) (i : Fin m) : ν.w i j = 0 := by
  have hle := finSum_term_le (fun k => ν.w k j) (fun k => ν.nonneg k j) i
  have hnn := ν.nonneg i j
  have hsum : finSum (fun k => ν.w k j) = 0 := h0
  grind

/-- Headline Theorem 10: Exact Law of Total Variance on arbitrary finite joint distributions
    `Var_ν(f) = E_ν[Var(f | Y)] + Var_ν(E[f | Y])`. -/
theorem law_of_total_variance_block {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K) :
    jointVar ν f =
      finExp ν.margB (condVarB ν f) + finVar ν.margB (condExpB ν f) := by
  let μ := jointExp ν f
  have htower : finExp ν.margB (condExpB ν f) = μ := by
    simp only [finExp, μ, jointExp]
    rw [finSum_comm]
    apply finSum_congr
    intro j
    simp only [condExpB]
    split
    · rename_i hp0
      have hw0 : ∀ i, ν.w i j = 0 := joint_weight_zero_of_marg_zero ν hp0
      rw [hp0]
      have hfz : finSum (fun i => ν.w i j * f i j) = 0 := by
        calc finSum (fun i => ν.w i j * f i j)
            = finSum (fun _ => (0 : K)) := finSum_congr (fun i => by rw [hw0 i]; grind)
          _ = 0 := finSum_zero
      rw [hfz]; grind
    · rename_i hpne
      grind
  unfold jointVar finExp finVar
  rw [htower]
  rw [finSum_comm, ← finSum_add]
  apply finSum_congr
  intro j
  let pj := ν.margB.w j
  let mj := condExpB ν f j
  by_cases hp0 : pj = 0
  · have hw0 : ∀ i, ν.w i j = 0 := joint_weight_zero_of_marg_zero ν hp0
    have hlhs : finSum (fun i => ν.w i j * ((f i j - μ) * (f i j - μ))) = 0 := by
      calc finSum (fun i => ν.w i j * ((f i j - μ) * (f i j - μ)))
          = finSum (fun _ => (0 : K)) := finSum_congr (fun i => by rw [hw0 i]; grind)
        _ = 0 := finSum_zero
    rw [hlhs]
    change (0 : K) = pj * condVarB ν f j + pj * ((mj - μ) * (mj - μ))
    rw [hp0]; grind
  · have hcv : pj * condVarB ν f j = finSum (fun i => ν.w i j * ((f i j - mj) * (f i j - mj))) := by
      unfold condVarB
      simp only [show ν.margB.w j = pj from rfl, hp0, ↓reduceIte]
      rw [← finSum_mul_left]
      exact finSum_congr (fun i => by grind)
    have hcross : finSum (fun i => ν.w i j * (f i j - mj)) = 0 := by
      have h1 : finSum (fun i => ν.w i j * (f i j - mj)) =
          finSum (fun i => ν.w i j * f i j) - finSum (fun i => ν.w i j) * mj := by
        calc finSum (fun i => ν.w i j * (f i j - mj))
            = finSum (fun i => ν.w i j * f i j - ν.w i j * mj) := finSum_congr (fun i => by grind)
          _ = finSum (fun i => ν.w i j * f i j) - finSum (fun i => ν.w i j * mj) := finSum_sub _ _
          _ = finSum (fun i => ν.w i j * f i j) - finSum (fun i => ν.w i j) * mj := by
              rw [finSum_mul_right]
      have hmj : mj = finSum (fun i => ν.w i j * f i j) / pj := by
        change condExpB ν f j = _
        unfold condExpB
        simp only [show ν.margB.w j = pj from rfl, hp0, ↓reduceIte]
      rw [h1, hmj]
      change finSum (fun i => ν.w i j * f i j) - pj * (finSum (fun i => ν.w i j * f i j) / pj) = 0
      grind
    change finSum (fun i => ν.w i j * ((f i j - μ) * (f i j - μ))) =
      pj * condVarB ν f j + pj * ((mj - μ) * (mj - μ))
    rw [hcv]
    have hexp : finSum (fun i => ν.w i j * ((f i j - μ) * (f i j - μ))) =
        finSum (fun i => ν.w i j * ((f i j - mj) * (f i j - mj))) +
          2 * (mj - μ) * finSum (fun i => ν.w i j * (f i j - mj)) +
          finSum (fun i => ν.w i j) * ((mj - μ) * (mj - μ)) := by
      have h1 : finSum (fun i => ν.w i j * ((f i j - μ) * (f i j - μ))) =
          finSum (fun i => (ν.w i j * ((f i j - mj) * (f i j - mj)) +
            (2 * (mj - μ)) * (ν.w i j * (f i j - mj))) + ν.w i j * ((mj - μ) * (mj - μ))) :=
        finSum_congr (fun i => by grind)
      rw [h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_right]
    rw [hexp, hcross]
    change finSum (fun i => ν.w i j * ((f i j - mj) * (f i j - mj))) + 2 * (mj - μ) * 0 +
        pj * ((mj - μ) * (mj - μ)) =
      finSum (fun i => ν.w i j * ((f i j - mj) * (f i j - mj))) + pj * ((mj - μ) * (mj - μ))
    grind

/-- Headline Theorem 11: Measure-free single-coordinate conditional variance bound (v1 Lemma 3.2).
    Holds for EVERY joint distribution ν (no independence required!). -/
theorem cond_var_le_quarter_osc_sq {m n : Nat} (ν : JointDist K m n) (f : Fin m → Fin n → K)
    {Δ : K} (hΔ : (0 : K) ≤ Δ)
    (hosc : ∀ j, ∃ lo hi : K, hi - lo ≤ Δ ∧ (∀ i, lo ≤ f i j) ∧ (∀ i, f i j ≤ hi)) :
    finExp ν.margB (condVarB ν f) ≤ (Δ * Δ) / 4 := by
  have hpoint : ∀ j : Fin n, condVarB ν f j ≤ (Δ * Δ) / 4 := by
    intro j
    by_cases hp0 : ν.margB.w j = 0
    · unfold condVarB
      simp only [hp0, ↓reduceIte]
      exact div_nonneg_of (sq_nonneg Δ) zero_lt_four_k
    · have hp : (0 : K) < ν.margB.w j := by
        have hnn := ν.margB.nonneg j
        grind
      rcases hosc j with ⟨lo, hi, hdiff, hlo, hhi⟩
      have hfib : condVarB ν f j = finVar (fiberDist ν j hp) (fun i => f i j) := by
        have hm : condExpB ν f j = finExp (fiberDist ν j hp) (fun i => f i j) := by
          unfold condExpB finExp fiberDist
          simp only [hp0, ↓reduceIte]
          calc finSum (fun i => ν.w i j * f i j) / ν.margB.w j
              = finSum (fun i => ν.w i j * f i j) * (1 / ν.margB.w j) := by grind
            _ = finSum (fun i => (ν.w i j * f i j) * (1 / ν.margB.w j)) := (finSum_mul_right _ _).symm
            _ = finSum (fun i => ν.w i j / ν.margB.w j * f i j) := finSum_congr (fun i => by grind)
        unfold condVarB finVar fiberDist
        simp only [hp0, ↓reduceIte]
        rw [hm]
        rfl
      rw [hfib]
      have hpop := popoviciu_var_le_quarter_osc_sq (fiberDist ν j hp) (fun i => f i j) hlo hhi
      have hdiff_nn : (0 : K) ≤ hi - lo := by
        cases m with
        | zero =>
          exfalso
          have hz : ν.margB.w j = 0 := rfl
          exact hp0 hz
        | succ k =>
          have h1 := hlo ⟨0, by omega⟩
          have h2 := hhi ⟨0, by omega⟩
          grind
      have hsq_le : (hi - lo) * (hi - lo) ≤ Δ * Δ := by
        have h1 := mul_le_mul_right_nonneg hdiff_nn hdiff
        have h2 := mul_le_mul_left_nonneg hΔ hdiff
        exact Std.IsPreorder.le_trans _ _ _ h1 h2
      have hdiv := div_le_div_of_pos hsq_le zero_lt_four_k
      exact Std.IsPreorder.le_trans _ _ _ hpop hdiv
  have h1 := finExp_le ν.margB hpoint
  rw [finExp_const] at h1
  exact h1

/-- Headline Theorem 12: Subadditivity of coordinate oscillation across local polymer sums. -/
theorem osc_sum_subadditive {m k : Nat} (terms : Fin k → Fin m → K)
    (lo hi δ : Fin k → K)
    (hlo : ∀ r i, lo r ≤ terms r i)
    (hhi : ∀ r i, terms r i ≤ hi r)
    (hδ : ∀ r, hi r - lo r ≤ δ r) :
    ∃ LO HI : K, HI - LO ≤ finSum δ ∧
      (∀ i, LO ≤ finSum (fun r => terms r i)) ∧
      (∀ i, finSum (fun r => terms r i) ≤ HI) := by
  refine ⟨finSum lo, finSum hi, ?_, ?_, ?_⟩
  · rw [← finSum_sub]
    exact finSum_le_finSum hδ
  · intro i
    exact finSum_le_finSum (fun r => hlo r i)
  · intro i
    exact finSum_le_finSum (fun r => hhi r i)

end OrderedFieldHelpers
end EfronSteinPolymerB6
