import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# PP-35 · Parity of the index entering the ordinary SU(2) anomaly

The highest-weight label `n = 2j` denotes the isospin-`j` multiplet, whose
doubled Cartan weights are `n, n - 2, ..., -n`. The quadratic index is normalized
to 1 on the doublet. Its parity has period four by Vandermonde's identity.

For a finite collection of left-handed Weyl multiplets, the sign from the
ordinary anomaly is modeled by independent factors `(-1)^index`. The relation
between this sign and the four-dimensional fermion measure is an external
physical input. The `π₄(SU(2))` computation, spectral flow, the five-dimensional
mod-two index theorem, and the anomaly on non-spin manifolds are outside this
model.

Standard Model supplement (PP-35.5, appended 2026-12-25 by Claude Opus 5.5 medium for the PP-12
restore). The left-handed Weyl multiplets of one generation, indexed as the colours of `Q`, `u^c`,
`d^c`, then `L` and `e^c`, carry doubled isospins `1, 0, 0, 1, 0`. There are four doublets (three
colours of `Q` and `L`), so the modeled sign is trivial for any number of generations. The field
content is a hypothesis of the model.
-/

namespace Coelestis.ParticlePhysics

open scoped BigOperators

/-- Quadratic index on the spin-`n/2` label, normalized to 1 on the doublet. -/
def su2QuadraticIndex (n : ℕ) : ℕ := (n + 2).choose 3

/-- The doubled Cartan weights have squared sum twice the doublet-normalized index. -/
theorem su2QuadraticIndex_weight_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((n : ℤ) - 2 * (k : ℤ)) ^ 2) =
      2 * (su2QuadraticIndex n : ℤ) := by
  let P (k : ℕ) : ℤ :=
    4 * k * ((k : ℤ) - 1) * ((k : ℤ) - 2) +
      (6 - 6 * (n : ℤ)) * k * ((k : ℤ) - 1) + 3 * (n : ℤ) ^ 2 * k
  have hSum :
      3 * (∑ k ∈ Finset.range (n + 1), ((n : ℤ) - 2 * (k : ℤ)) ^ 2) =
        (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (P (k + 1) - P k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [P, Nat.cast_add, Nat.cast_one]
        ring
      _ = P (n + 1) - P 0 := Finset.sum_range_sub P (n + 1)
      _ = _ := by
        simp only [P, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring
  have hIndex : 6 * su2QuadraticIndex n = (n + 2) * (n + 1) * n := by
    unfold su2QuadraticIndex
    rw [← show Nat.factorial 3 = 6 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.descFactorial, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hIndexInt := congrArg (fun x : ℕ => (x : ℤ)) hIndex
  push_cast at hIndexInt
  have hScaled :
      3 * (∑ k ∈ Finset.range (n + 1), ((n : ℤ) - 2 * (k : ℤ)) ^ 2) =
        6 * (su2QuadraticIndex n : ℤ) := by
    linear_combination hSum - hIndexInt
  omega

private theorem su2QuadraticIndex_period (n : ℕ) :
    su2QuadraticIndex (n + 4) % 2 = su2QuadraticIndex n % 2 := by
  unfold su2QuadraticIndex
  rw [show n + 4 + 2 = n + 2 + 4 by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, Nat.choose_one_right, show (4 : ℕ).choose 2 = 6 by decide]
  omega

/-- The index is odd precisely in the isospins `2r + 1/2`. -/
theorem su2QuadraticIndex_odd_iff (n : ℕ) :
    Odd (su2QuadraticIndex n) ↔ n % 4 = 1 := by
  rw [Nat.odd_iff]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · have hSmaller := ih (n - 4) (by omega)
      rw [← show n - 4 + 4 = n by omega, su2QuadraticIndex_period, hSmaller]
      omega

/-- The modeled product of sign factors is trivial precisely when the number of
multiplets of isospin `2r + 1/2` is even, counting each species separately. -/
theorem su2_anomaly_sign_eq_one_iff {ι : Type*} (s : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ s, (-1 : ℤ) ^ su2QuadraticIndex (n i)) = 1 ↔
      Even (s.filter (fun i => n i % 4 = 1)).card := by
  classical
  have hProduct : (∏ i ∈ s, (-1 : ℤ) ^ su2QuadraticIndex (n i)) =
      (-1 : ℤ) ^ (s.filter (fun i => n i % 4 = 1)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, ih]
      by_cases hWeight : n i % 4 = 1
      · have hOdd := (su2QuadraticIndex_odd_iff (n i)).2 hWeight
        rw [hOdd.neg_one_pow, Finset.filter_insert, ite_eq_left hWeight,
          Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_filter.mp hm).1),
          pow_succ, mul_comm]
      · have hEven : Even (su2QuadraticIndex (n i)) := by
          rw [← Nat.not_odd_iff_even, su2QuadraticIndex_odd_iff]
          exact hWeight
        simp [hEven.neg_one_pow, Finset.filter_insert, hWeight]
  rw [hProduct]
  exact neg_one_pow_eq_one_iff_even (by decide)

/-- With doublets alone, invariance of the modeled fermion sign requires an even count. -/
theorem su2_doublet_sign_eq_one_iff (count : ℕ) :
    (∏ _i ∈ Finset.range count, (-1 : ℤ) ^ su2QuadraticIndex 1) = 1 ↔ Even count := by
  simpa using su2_anomaly_sign_eq_one_iff (Finset.range count) (fun _ => 1)

/-! ## PP-12 restore (appended 2026-12-25, Claude Opus 5.5 medium): Standard Model doublet count. -/

/-- Doubled SU(2) isospin of the left-handed Weyl multiplets of one generation, indexed by
`Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit` = colours of `Q`, colours of `u^c`, colours of `d^c`,
then `L` and `e^c`. -/
def smDoubledIsospin : Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

/-- **PP-35.5 · Doublet count of the Standard Model.** One generation has four Weyl doublets
(three colours of `Q` and `L`), and for any number of generations the modeled ordinary SU(2)
anomaly sign (PP-35.3) is trivial. -/
theorem sm_generations_su2_doublet_count_sign (nGen : ℕ) :
    (Finset.univ.filter (fun s => smDoubledIsospin s % 4 = 1)).card = 4 ∧
      (∏ s ∈ (Finset.univ : Finset (Fin nGen × (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit))),
        (-1 : ℤ) ^ su2QuadraticIndex (smDoubledIsospin s.2)) = 1 := by
  have hCount : (Finset.univ.filter (fun s => smDoubledIsospin s % 4 = 1)).card = 4 := by
    decide
  refine ⟨hCount, ?_⟩
  have hOne : (∏ s ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit)),
      (-1 : ℤ) ^ su2QuadraticIndex (smDoubledIsospin s)) = 1 :=
    (su2_anomaly_sign_eq_one_iff Finset.univ smDoubledIsospin).2 (by rw [hCount]; decide)
  rw [← Finset.univ_product_univ, Finset.prod_product]
  simp only [hOne, Finset.prod_const_one]

end Coelestis.ParticlePhysics
