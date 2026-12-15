-- Atlas Coelestis compatibility port: updated one Mathlib polynomial lemma name.
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

namespace PC621

/-- Falling-product binomial with upper argument m/2. -/
def halfChoose (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => halfChoose m j * ((m : ℚ) - 2*j) / (2*(j+1))

theorem halfChoose_pos (m j : ℕ) (h : 2*j ≤ m) : 0 < halfChoose m j := by
  induction j with
  | zero => simp [halfChoose]
  | succ j ih =>
    have hj : 2*j < m := by omega
    have hc : (2 : ℚ)*j < m := by exact_mod_cast hj
    exact div_pos (mul_pos (ih (by omega)) (sub_pos.mpr hc)) (by positivity)

/-- Signed binomial difference with the negative lower index interpreted as zero. -/
def gap (m : ℕ) : ℕ → ℚ
  | 0 => m.choose 0
  | h+1 => (m.choose (h+1) : ℚ) - m.choose h

theorem gap_pos (m h : ℕ) (bound : 2*h ≤ m) : 0 < gap m h := by
  cases h with
  | zero => simp [gap]
  | succ h =>
    have hp : 0 < m.choose h := Nat.choose_pos (by omega)
    have hlt : h+1 < m-h := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hlt hp
    rw [← Nat.choose_succ_right_eq] at hm
    have hgap : m.choose h < m.choose (h+1) := by
      by_contra! hle
      exact (not_lt_of_ge (Nat.mul_le_mul_right (h+1) hle)) hm
    exact sub_pos.mpr (by exact_mod_cast hgap)

/-- Coefficient at order p of x^(2j+1) (1+x)^(ℓ+t-j). -/
def shiftedChoose (l t j p : ℕ) : ℚ :=
  if 2*j+1 ≤ p then ((l+t-j).choose (p-(2*j+1)) : ℚ) else 0

def term (m l t p j : ℕ) : ℚ :=
  halfChoose m j * gap (m-2*j) (t-j) * shiftedChoose l t j p

def coefficient (m l t p : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t+1), term m l t p j

theorem term_nonneg {m l t p j : ℕ} (ht : 2*t ≤ m) (hj : j ≤ t) :
    0 ≤ term m l t p j := by
  have hw := halfChoose_pos m j (by omega)
  have hg := gap_pos (m-2*j) (t-j) (by omega)
  unfold term shiftedChoose
  split <;> positivity

theorem coefficient_nonneg {m l t p : ℕ} (ht : 2*t ≤ m) :
    0 ≤ coefficient m l t p :=
  Finset.sum_nonneg fun _ hj => term_nonneg ht (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem coefficient_pos {m l t p : ℕ} (ht : 2*t ≤ m) (hp : 1 ≤ p)
    (hdeg : p-1 ≤ l+t) : 0 < coefficient m l t p := by
  have hbin : 0 < (l+t).choose (p-1) := Nat.choose_pos hdeg
  have hgap := gap_pos m t ht
  have hzero : 0 < term m l t p 0 := by
    simpa [term, halfChoose, shiftedChoose, hp] using
      mul_pos hgap (show (0 : ℚ) < ((l+t).choose (p-1) : ℚ) by exact_mod_cast hbin)
  exact lt_of_lt_of_le hzero (Finset.single_le_sum
    (fun j hj => term_nonneg ht (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (show 0 ∈ Finset.range (t+1) by simp))

/-- For dimensions n ≥ 2 the doubled upper index is 2ℓ+n+2t−2.
Every coefficient is nonnegative, with t=p−1 giving one strictly positive coefficient. -/
theorem physical_coefficients (n l p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    (∀ t, 0 ≤ coefficient (2*l+n+2*t-2) l t p) ∧
    0 < coefficient (2*l+n+2*(p-1)-2) l (p-1) p := by
  constructor
  · intro t
    exact coefficient_nonneg (by omega)
  · exact coefficient_pos (by omega) hp (by omega)

open Polynomial

noncomputable def expanded (m l t : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (t+1),
    C (halfChoose m j * gap (m-2*j) (t-j)) *
      (X^(2*j+1) * (1+X)^(l+t-j))

theorem expanded_coeff (m l t p : ℕ) :
    (expanded m l t).coeff p = coefficient m l t p := by
  simp only [expanded, coefficient, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow, term, shiftedChoose]

theorem physical_polynomial (n l p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    (∀ t, 0 ≤ (expanded (2*l+n+2*t-2) l t).coeff p) ∧
    0 < (expanded (2*l+n+2*(p-1)-2) l (p-1)).coeff p := by
  simpa only [expanded_coeff] using physical_coefficients n l p hn hp

#print axioms physical_polynomial
end PC621
