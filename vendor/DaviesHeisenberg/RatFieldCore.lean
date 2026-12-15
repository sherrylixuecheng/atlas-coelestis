/-
  RatFieldCore.lean
  Standalone zero-Mathlib linearly ordered field lemmas (built on Lean 4.36.0's core
  Lean.Grind.Field + Lean.Grind.OrderedRing), finite sums over Fin n, matrix algebra,
  KMS inner product, weighted-average Rayleigh principle, Cauchy-Schwarz, and power
  inequalities for artanh series bounds.
  Compiled with Lean 4.36.0 (-DwarningAsError=true, 0 sorry, 0 native_decide).
-/

namespace DaviesHeisenberg

-- ============================================================
-- Ordered-Field Helpers (zero Mathlib, Lean 4.36.0 core only)
-- ============================================================

section OrderedFieldHelpers

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem mul_nonneg_of {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; have : (0 : F) * b = 0 := by grind
    rw [this]; exact Std.Refl.refl 0
  · by_cases hb0 : b = 0
    · subst hb0; have : a * (0 : F) = 0 := by grind
      rw [this]; exact Std.Refl.refl 0
    · have ha' : (0 : F) < a := by grind
      have hb' : (0 : F) < b := by grind
      have hpos : (0 : F) * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
      grind

omit [Std.LawfulOrderLT F] in
theorem mul_pos_of {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b := by
  have h : (0 : F) * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

omit [Std.LawfulOrderLT F] in
theorem mul_neg_of_pos_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) : a * b < 0 := by
  have h : a * b < a * 0 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  grind

theorem mul_le_mul_nonneg_left {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ c * (b - a) := mul_nonneg_of hc (by grind)
  have h2 : c * (b - a) = c * b - c * a := by grind
  grind

theorem mul_le_mul_nonneg_right {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  have h1 := mul_le_mul_nonneg_left h hc
  grind

theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  by_cases h : (0 : F) ≤ a
  · exact mul_nonneg_of h h
  · have hneg : (0 : F) ≤ -a := by grind
    have hmul := mul_nonneg_of hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    grind

theorem sq_pos_of_ne {a : F} (ha : a ≠ 0) : (0 : F) < a * a := by
  by_cases h : (0 : F) ≤ a
  · exact mul_pos_of (by grind) (by grind)
  · have hneg : (0 : F) < -a := by grind
    have hmul := mul_pos_of hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    grind

theorem inv_pos_of {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  by_cases h : a⁻¹ ≤ 0
  · exfalso
    have h1 : a * a⁻¹ ≤ a * 0 := mul_le_mul_nonneg_left h (by grind)
    have h2 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    grind
  · grind

theorem le_div_iff_of {a b c : F} (hc : (0 : F) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_nonneg_right h (by grind : (0 : F) ≤ c)
    have h2 : (b / c) * c = b := by grind
    grind
  · intro h
    have hinv : (0 : F) < c⁻¹ := inv_pos_of hc
    have h1 := mul_le_mul_nonneg_right h (by grind : (0 : F) ≤ c⁻¹)
    have h2 : (a * c) * c⁻¹ = a := by grind
    have h3 : b * c⁻¹ = b / c := by grind
    grind

theorem div_le_iff_of {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_nonneg_right h (by grind : (0 : F) ≤ c)
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have hinv : (0 : F) < c⁻¹ := inv_pos_of hc
    have h1 := mul_le_mul_nonneg_right h (by grind : (0 : F) ≤ c⁻¹)
    have h2 : (b * c) * c⁻¹ = b := by grind
    have h3 : a * c⁻¹ = a / c := by grind
    grind

theorem div_lt_iff_of {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hc
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have hinv : (0 : F) < c⁻¹ := inv_pos_of hc
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hinv
    have h2 : (b * c) * c⁻¹ = b := by grind
    have h3 : a * c⁻¹ = a / c := by grind
    grind

theorem lt_div_iff_of {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hc
    have h2 : (b / c) * c = b := by grind
    grind
  · intro h
    have hinv : (0 : F) < c⁻¹ := inv_pos_of hc
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hinv
    have h2 : (a * c) * c⁻¹ = a := by grind
    have h3 : b * c⁻¹ = b / c := by grind
    grind

theorem sub_sq_le_two_mul_sq_add_sq (a b : F) : (a - b) * (a - b) ≤ 2 * (a * a + b * b) := by
  have h : (0 : F) ≤ (a + b) * (a + b) := sq_nonneg (a + b)
  have heq : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by grind
  grind

/-- Weighted Young inequality for Bohr intertwining:
    for r > 0, (a - b)^2 <= (1 + r^-1) a^2 + (1 + r) b^2. -/
theorem weighted_sub_sq_le {r : F} (hr : (0 : F) < r) (a b : F) :
    (a - b) * (a - b) ≤ (1 + r⁻¹) * (a * a) + (1 + r) * (b * b) := by
  have hsq : (0 : F) ≤ r⁻¹ * ((a + r * b) * (a + r * b)) :=
    mul_nonneg_of (by have := inv_pos_of hr; grind) (sq_nonneg _)
  have heq : (a - b) * (a - b) + r⁻¹ * ((a + r * b) * (a + r * b)) =
      (1 + r⁻¹) * (a * a) + (1 + r) * (b * b) := by
    have hne : r ≠ 0 := by grind
    grind
  grind

end OrderedFieldHelpers

-- ============================================================
-- Finite Sums over Fin n
-- ============================================================

section FinSums

variable {F : Type} [Lean.Grind.Field F]

def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_zero (n : Nat) : finSum (fun (_ : Fin n) => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSum (fun (_ : Fin k) => (0 : F)) + 0 = 0
    rw [ih]; grind

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSum (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ =
           finSum (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    rw [ih (fun i => h i.castSucc), h]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => change (0 : F) = 0 + 0; grind
  | succ k ih =>
    change finSum (fun i => f i.castSucc + g i.castSucc) + (f ⟨k, _⟩ + g ⟨k, _⟩) =
           (finSum (fun i => f i.castSucc) + f ⟨k, _⟩) + (finSum (fun i => g i.castSucc) + g ⟨k, _⟩)
    rw [ih]; grind

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => change (0 : F) = -(0 : F); grind
  | succ k ih =>
    change finSum (fun i => -f i.castSucc) + (-f ⟨k, _⟩) = -(finSum (fun i => f i.castSucc) + f ⟨k, _⟩)
    rw [ih]; grind

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h : finSum (fun i => f i - g i) = finSum (fun i => f i + -g i) :=
    finSum_congr (fun i => by grind)
  rw [h, finSum_add, finSum_neg]; grind

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => change (0 : F) = c * 0; grind
  | succ k ih =>
    change finSum (fun i => c * f i.castSucc) + c * f ⟨k, _⟩ =
           c * (finSum (fun i => f i.castSucc) + f ⟨k, _⟩)
    rw [ih]; grind

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => change (0 : F) = 0 * c; grind
  | succ k ih =>
    change finSum (fun i => f i.castSucc * c) + f ⟨k, _⟩ * c =
           (finSum (fun i => f i.castSucc) + f ⟨k, _⟩) * c
    rw [ih]; grind

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : F) = finSum (fun (_ : Fin n) => (0 : F))
    exact (finSum_zero n).symm
  | succ k ih =>
    change finSum (fun i : Fin k => finSum (fun j => f i.castSucc j)) +
           finSum (fun j => f ⟨k, _⟩ j) =
           finSum (fun j => finSum (fun i : Fin k => f i.castSucc j) + f ⟨k, _⟩ j)
    rw [ih, ← finSum_add]

theorem finSum_ite_eq {n : Nat} (i0 : Fin n) (g : Fin n → F) :
    finSum (fun j => if i0 = j then g j else (0 : F)) = g i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    change finSum (fun j : Fin k => if i0 = j.castSucc then g j.castSucc else 0) +
           (if i0 = ⟨k, Nat.lt_succ_self k⟩ then g ⟨k, Nat.lt_succ_self k⟩ else 0) = g i0
    by_cases hlt : i0.val < k
    · have hne : i0 ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [hne, ↓reduceIte]
      have hcongr : ∀ j : Fin k, (if i0 = j.castSucc then g j.castSucc else (0 : F)) =
          (if (⟨i0.val, hlt⟩ : Fin k) = j then g j.castSucc else 0) := by
        intro j
        by_cases h : (⟨i0.val, hlt⟩ : Fin k) = j
        · have hv : i0.val = j.val := congrArg Fin.val h
          have h' : i0 = j.castSucc := Fin.ext hv
          rw [show (if i0 = j.castSucc then g j.castSucc else (0 : F)) = g j.castSucc by simp [h'],
              show (if (⟨i0.val, hlt⟩ : Fin k) = j then g j.castSucc else (0 : F)) = g j.castSucc by simp [h]]
        · have h' : i0 ≠ j.castSucc := fun heq => by
            have hv : i0.val = j.val := congrArg Fin.val heq
            exact h (Fin.ext hv)
          rw [show (if i0 = j.castSucc then g j.castSucc else (0 : F)) = 0 by simp [h'],
              show (if (⟨i0.val, hlt⟩ : Fin k) = j then g j.castSucc else (0 : F)) = 0 by simp [h]]
      rw [finSum_congr hcongr, ih ⟨i0.val, hlt⟩ (fun j => g j.castSucc)]
      grind
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i0.isLt) (Nat.le_of_not_lt hlt))
      simp only [heq, ↓reduceIte]
      have hzero : ∀ j : Fin k, (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then g j.castSucc else (0 : F)) = 0 := by
        intro j
        have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
          intro h; have hv := congrArg Fin.val h; exact Nat.ne_of_gt j.isLt hv
        simp only [hne, ↓reduceIte]
      rw [finSum_congr hzero, finSum_zero]
      grind

end FinSums

section OrderedFinSums

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum f := by
  induction n with
  | zero => exact Std.Refl.refl 0
  | succ k ih =>
    change (0 : F) ≤ finSum (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem finSum_le_finSum {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  have h1 : (0 : F) ≤ finSum (fun i => g i - f i) :=
    finSum_nonneg (fun i => by have := h i; grind)
  rw [finSum_sub] at h1
  grind

theorem finSum_lt_finSum_of_exists_lt {n : Nat} {f g : Fin n → F}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    finSum f < finSum g := by
  induction n with
  | zero => rcases hlt with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    change finSum (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ <
           finSum (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    rcases hlt with ⟨i0, hi0⟩
    by_cases hk : i0.val < k
    · have hrec := ih (fun i => hle i.castSucc) ⟨⟨i0.val, hk⟩, hi0⟩
      have hlast := hle ⟨k, Nat.lt_succ_self k⟩
      grind
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i0.isLt) (Nat.le_of_not_lt hk))
      rw [heq] at hi0
      have hpref := finSum_le_finSum (fun i => hle i.castSucc)
      grind

theorem finSum_single_le {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) (i0 : Fin n) :
    f i0 ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    change f i0 ≤ finSum (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    by_cases hlt : i0.val < k
    · have h1 : f i0 = f (⟨i0.val, hlt⟩ : Fin k).castSucc := rfl
      rw [h1]
      have hrec := ih (fun i => h i.castSucc) ⟨i0.val, hlt⟩
      have hlast := h ⟨k, Nat.lt_succ_self k⟩
      grind
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i0.isLt) (Nat.le_of_not_lt hlt))
      rw [heq]
      have hpref := finSum_nonneg (fun i => h i.castSucc)
      grind

theorem finSum_pos_exists {n : Nat} {w : Fin n → F}
    (hw : ∀ i, (0 : F) ≤ w i) (hpos : (0 : F) < finSum w) :
    ∃ i : Fin n, (0 : F) < w i :=
  Classical.byContradiction fun hno => by
    have hzero : ∀ i, w i = 0 := by
      intro i
      have h1 := hw i
      have h2 : ¬ (0 : F) < w i := fun h => hno ⟨i, h⟩
      grind
    have hsum0 : finSum w = 0 := by rw [finSum_congr hzero, finSum_zero]
    grind

/-- Headline Theorem 1 (Discrete Weighted-Average Rayleigh Principle):
    If weights w_i >= 0 with total sum W > 0, support condition (w_i = 0 -> num_i = 0),
    and sum_i num_i >= c * sum_i w_i, then there exists an active index i* with
    w_{i*} > 0 and num_{i*} >= c * w_{i*}. -/
theorem exists_rayleigh_ge_avg {n : Nat} (num w : Fin n → F) (c : F)
    (hw : ∀ i, (0 : F) ≤ w i)
    (hsupp : ∀ i, w i = 0 → num i = 0)
    (hsum_pos : (0 : F) < finSum w)
    (havg : c * finSum w ≤ finSum num) :
    ∃ i : Fin n, (0 : F) < w i ∧ c * w i ≤ num i :=
  Classical.byContradiction fun hno => by
    have hle_all : ∀ i : Fin n, num i ≤ c * w i := by
      intro i
      by_cases hwi : (0 : F) < w i
      · have hnot : ¬ c * w i ≤ num i := fun h => hno ⟨i, hwi, h⟩
        grind
      · have h0 : w i = 0 := by have := hw i; grind
        have hn0 := hsupp i h0
        rw [hn0, h0]; grind
    rcases finSum_pos_exists hw hsum_pos with ⟨i0, hi0⟩
    have hlt_i0 : num i0 < c * w i0 := by
      have hnot : ¬ c * w i0 ≤ num i0 := fun h => hno ⟨i0, hi0, h⟩
      have := hle_all i0
      grind
    have hsum_lt : finSum num < finSum (fun i => c * w i) :=
      finSum_lt_finSum_of_exists_lt hle_all ⟨i0, hlt_i0⟩
    rw [finSum_mul_left] at hsum_lt
    grind

/-- Headline Theorem 2 (Exact Finite-Sum Cauchy-Schwarz Inequality):
    (sum_i a_i b_i)^2 <= (sum_i a_i^2) * (sum_i b_i^2). -/
theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → F) :
    (finSum (fun i => a i * b i)) * (finSum (fun i => a i * b i)) ≤
    finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  have hnonneg : (0 : F) ≤ finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hexp : finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (finSum (fun i => a i * a i) * finSum (fun j => b j * b j) -
        finSum (fun i => a i * b i) * finSum (fun j => a j * b j)) := by
    have hterm : ∀ i j : Fin n,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        2 * ((a i * b i) * (a j * b j)) := fun i j => by grind
    rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j))]
    rw [finSum_congr (fun i => finSum_sub _ _), finSum_sub]
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
    have s1 : finSum (fun i => finSum (fun j => (a i * a i) * (b j * b j))) =
        finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
    have s2 : finSum (fun i => finSum (fun j => (a j * a j) * (b i * b i))) =
        finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_comm, finSum_congr (fun j => finSum_mul_left _ _), finSum_mul_right]
    have s3 : finSum (fun i => finSum (fun j => (2 : F) * ((a i * b i) * (a j * b j)))) =
        2 * (finSum (fun i => a i * b i) * finSum (fun j => a j * b j)) := by
      rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_left,
          finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
    rw [s1, s2, s3]; grind
  rw [hexp] at hnonneg
  grind

end OrderedFinSums

/-- Headline Theorem 3 (Power-Series Denominator Comparison for artanh(x) > 3x/(3 - x^2)):
    For every natural number k, 2*k + 1 <= 3^k (and strictly < for k >= 2). -/
theorem nat_two_mul_add_one_le_three_pow (k : Nat) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have h1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem nat_two_mul_add_one_lt_three_pow {k : Nat} (hk : 2 ≤ k) : 2 * k + 1 < 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have h1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hm : 2 ≤ m
    · have := ih hm; omega
    · have : m = 1 := by omega
      subst this; decide

-- ============================================================
-- Matrix Algebra & KMS Inner Product over Ordered Field F
-- ============================================================

abbrev Mat (F : Type) (n : Nat) := Fin n → Fin n → F

section MatrixCore

variable {F : Type} [Lean.Grind.Field F]

def matZero (n : Nat) : Mat F n := fun _ _ => 0
def matId (n : Nat) : Mat F n := fun i j => if i = j then 1 else 0
def matAdd {n : Nat} (A B : Mat F n) : Mat F n := fun i j => A i j + B i j
def matSub {n : Nat} (A B : Mat F n) : Mat F n := fun i j => A i j - B i j
def matScale {n : Nat} (c : F) (A : Mat F n) : Mat F n := fun i j => c * A i j
def matTr {n : Nat} (A : Mat F n) : F := finSum (fun i => A i i)
def matT {n : Nat} (A : Mat F n) : Mat F n := fun i j => A j i
def matMul {n : Nat} (A B : Mat F n) : Mat F n :=
  fun i j => finSum (fun k => A i k * B k j)
def matComm {n : Nat} (A B : Mat F n) : Mat F n := matSub (matMul A B) (matMul B A)
def matAntiComm {n : Nat} (A B : Mat F n) : Mat F n := matAdd (matMul A B) (matMul B A)
def matDiag {n : Nat} (d : Fin n → F) : Mat F n := fun i j => if i = j then d i else 0

theorem matMul_diag_left {n : Nat} (d : Fin n → F) (A : Mat F n) (i j : Fin n) :
    matMul (matDiag d) A i j = d i * A i j := by
  unfold matMul matDiag
  have h : ∀ k : Fin n, (if i = k then d i else (0 : F)) * A k j =
      if i = k then d i * A k j else 0 := by
    intro k; by_cases hik : i = k
    · simp only [hik, ↓reduceIte]
    · simp only [hik, ↓reduceIte]; grind
  rw [finSum_congr h, finSum_ite_eq i (fun k => d i * A k j)]

theorem matMul_diag_right {n : Nat} (A : Mat F n) (d : Fin n → F) (i j : Fin n) :
    matMul A (matDiag d) i j = A i j * d j := by
  unfold matMul matDiag
  have h : ∀ k : Fin n, A i k * (if k = j then d k else (0 : F)) =
      if j = k then A i k * d k else 0 := by
    intro k; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp only [hjk, hkj, ↓reduceIte]; grind
  rw [finSum_congr h, finSum_ite_eq j (fun k => A i k * d k)]

theorem matTr_mul_comm {n : Nat} (A B : Mat F n) :
    matTr (matMul A B) = matTr (matMul B A) := by
  unfold matTr matMul
  rw [finSum_comm]
  exact finSum_congr (fun i => finSum_congr (fun j => by grind))

/-- KMS inner product <A, B>_sigma = Tr(diag(s) A^T diag(s) B) = sum_{i,j} s_i s_j A_{ij} B_{ij}. -/
def kmsInner {n : Nat} (s : Fin n → F) (A B : Mat F n) : F :=
  finSum (fun i => finSum (fun j => s i * s j * (A i j * B i j)))

def kmsNormSq {n : Nat} (s : Fin n → F) (A : Mat F n) : F := kmsInner s A A

theorem kmsInner_symm {n : Nat} (s : Fin n → F) (A B : Mat F n) :
    kmsInner s A B = kmsInner s B A := by
  unfold kmsInner
  exact finSum_congr (fun i => finSum_congr (fun j => by grind))

theorem kmsInner_add_right {n : Nat} (s : Fin n → F) (A B C : Mat F n) :
    kmsInner s A (matAdd B C) = kmsInner s A B + kmsInner s A C := by
  unfold kmsInner matAdd
  rw [← finSum_add]
  refine finSum_congr (fun i => ?_)
  rw [← finSum_add]
  exact finSum_congr (fun j => by grind)

theorem kmsInner_sub_right {n : Nat} (s : Fin n → F) (A B C : Mat F n) :
    kmsInner s A (matSub B C) = kmsInner s A B - kmsInner s A C := by
  unfold kmsInner matSub
  rw [← finSum_sub]
  refine finSum_congr (fun i => ?_)
  rw [← finSum_sub]
  exact finSum_congr (fun j => by grind)

theorem kmsInner_scale_right {n : Nat} (s : Fin n → F) (c : F) (A B : Mat F n) :
    kmsInner s A (matScale c B) = c * kmsInner s A B := by
  unfold kmsInner matScale
  rw [← finSum_mul_left]
  refine finSum_congr (fun i => ?_)
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by grind)

/-- Headline Theorem 4 (Exact Trace Representation of the KMS Inner Product):
    kmsInner s A B = Tr(diag(s) A^T diag(s) B). -/
theorem kmsInner_eq_trace {n : Nat} (s : Fin n → F) (A B : Mat F n) :
    kmsInner s A B = matTr (matMul (matMul (matDiag s) (matT A)) (matMul (matDiag s) B)) := by
  unfold kmsInner matTr
  change finSum (fun i => finSum (fun j => s i * s j * (A i j * B i j))) =
         finSum (fun j => finSum (fun i =>
           matMul (matDiag s) (matT A) j i * matMul (matDiag s) B i j))
  rw [finSum_comm]
  refine finSum_congr (fun j => finSum_congr (fun i => ?_))
  rw [matMul_diag_left, matMul_diag_left]
  unfold matT
  grind

theorem kmsNormSq_sub {n : Nat} (s : Fin n → F) (X Y : Mat F n) :
    kmsNormSq s (matSub X Y) = kmsNormSq s X + kmsNormSq s Y - 2 * kmsInner s X Y := by
  unfold kmsNormSq kmsInner matSub
  rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
  refine finSum_congr (fun i => ?_)
  rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
  exact finSum_congr (fun j => by grind)

end MatrixCore

section OrderedMatrixCore

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem kmsNormSq_nonneg {n : Nat} (s : Fin n → F) (hs : ∀ i, (0 : F) ≤ s i) (A : Mat F n) :
    (0 : F) ≤ kmsNormSq s A := by
  unfold kmsNormSq kmsInner
  exact finSum_nonneg (fun i => finSum_nonneg (fun j =>
    mul_nonneg_of (mul_nonneg_of (hs i) (hs j)) (sq_nonneg (A i j))))

end OrderedMatrixCore

end DaviesHeisenberg
