import Coelestis.Elasticity.DislocationPileUpTip
import Mathlib.Tactic

/-!
# EA-13 · Position moments of a discrete dislocation pile-up

In the existing straight-slip-line model, a pinned leader is followed
by n mobile dislocations in glide equilibrium. Multiply the mobile
equations by the distance to the leader or its square. The leader's
weighted contribution is zero, and symmetrizing the pair interaction
gives a constant for the first weight and the sum of the two distances
for the second. These yield the first two moments of any such finite
equilibrium and a lower bound on its extent. The discrete equilibrium
itself is supplied. This does not identify the grain-size coefficient
or prove convergence to a continuum pile-up.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

private theorem pile_up_weighted_reciprocity {n : ℕ} (x w : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hZero : w 0 = 0)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    2 * τ * (∑ i, w i) =
      ∑ i, ∑ j, (w i - w j) * (A / (x i - x j)) := by
  let K (i j : Fin (n + 1)) : ℝ := A / (x i - x j)
  have hSwap (i j : Fin (n + 1)) : K j i = -K i j := by
    unfold K
    rw [show x j - x i = -(x i - x j) by ring, div_neg]
  have hBal (i : Fin (n + 1)) : w i * τ = ∑ j, w i * K i j := by
    rw [← Finset.mul_sum]
    by_cases hi : i = 0
    · simp [hi, hZero]
    · have he := hMobile i hi
      unfold discretePileUpDrive at he
      exact congrArg (fun q : ℝ => w i * q) (sub_eq_zero.mp he)
  have hW : τ * (∑ i, w i) = ∑ i, ∑ j, w i * K i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simpa only [mul_comm τ] using hBal i
  have hOpp : (∑ i, ∑ j, w j * K i j) = -(∑ i, ∑ j, w i * K i j) := by
    calc
      _ = ∑ i, ∑ j, w i * K j i := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hSwap i j, mul_neg]
  change 2 * τ * (∑ i, w i) = ∑ i, ∑ j, (w i - w j) * K i j
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hOpp, ← hW]
  ring

private theorem pile_up_sum_off_diagonal {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    (∑ j : Fin (n + 1), if i = j then 0 else c) = (n : ℝ) * c := by
  have heq : (fun j : Fin (n + 1) => if i = j then 0 else c) =
      fun j => c - (if i = j then c else 0) := by
    funext j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, Finset.sum_sub_distrib]
  simp [eq_comm, nsmul_eq_mul] <;> ring

/-- The first two position moments of the finite equilibrium, measured from
the pinned dislocation. The pinned term contributes zero to both sums. -/
theorem discretePileUp_position_moments {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hPositions : StrictMono x) (hτ : 0 < τ)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    (∑ i, (x i - x 0)) = A * (n : ℝ) * ((n : ℝ) + 1) / (2 * τ) ∧
      (∑ i, (x i - x 0) ^ 2) = (A * (n : ℝ) / τ) * (∑ i, (x i - x 0)) := by
  let y (i : Fin (n + 1)) := x i - x 0
  have hy (i j : Fin (n + 1)) : y i - y j = x i - x j := by unfold y; ring
  have h1 (i j : Fin (n + 1)) :
      (y i - y j) * (A / (x i - x j)) = if i = j then 0 else A := by
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, hy]
      field_simp [sub_ne_zero.mpr (hPositions.injective.ne hij)] <;> ring
  have h2 (i j : Fin (n + 1)) :
      (y i ^ 2 - y j ^ 2) * (A / (x i - x j)) =
        if i = j then 0 else A * (y i + y j) := by
    rw [show y i ^ 2 - y j ^ 2 = (y i + y j) * (y i - y j) by ring,
      mul_assoc, h1]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hFirst := pile_up_weighted_reciprocity x y A τ (by simp [y]) hMobile
  simp_rw [h1, pile_up_sum_off_diagonal] at hFirst
  have hF : 2 * τ * (∑ i, y i) = ((n : ℝ) + 1) * ((n : ℝ) * A) := by
    simpa [nsmul_eq_mul] using hFirst
  have hSecond := pile_up_weighted_reciprocity x (fun i => y i ^ 2) A τ
    (by simp [y]) hMobile
  simp only [h2] at hSecond
  let L := ∑ i, ∑ j, if i = j then 0 else A * y i
  let R := ∑ i, ∑ j, if i = j then 0 else A * y j
  have hSplit (i j : Fin (n + 1)) :
      (if i = j then 0 else A * (y i + y j)) =
        (if i = j then 0 else A * y i) + (if i = j then 0 else A * y j) := by
    by_cases hij : i = j <;> simp [hij, mul_add]
  simp_rw [hSplit, Finset.sum_add_distrib] at hSecond
  change 2 * τ * (∑ i, y i ^ 2) = L + R at hSecond
  have hRL : R = L := by
    unfold R L
    rw [Finset.sum_comm]
    simp only [eq_comm]
  have hL : L = (n : ℝ) * A * (∑ i, y i) := by
    unfold L
    simp_rw [pile_up_sum_off_diagonal, ← mul_assoc]
    rw [Finset.mul_sum]
  rw [hRL, hL] at hSecond
  change (∑ i, y i) = _ ∧ (∑ i, y i ^ 2) = _
  constructor
  · apply (eq_div_iff (by positivity : 2 * τ ≠ 0)).2
    linear_combination hF
  · rw [div_mul_eq_mul_div]
    apply (eq_div_iff hτ.ne').2
    linear_combination (1 / 2 : ℝ) * hSecond

/-- The last mobile dislocation lies at distance at least `A n / τ`
from the obstacle in every ordered equilibrium with a positive mobile count. -/
theorem discretePileUp_extent_lower {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hn : 0 < n) (hPositions : StrictMono x) (hA : 0 < A) (hτ : 0 < τ)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    A * (n : ℝ) / τ ≤ x (Fin.last n) - x 0 := by
  let y (i : Fin (n + 1)) := x i - x 0
  obtain ⟨hFirst, hSecond⟩ := discretePileUp_position_moments x A τ hPositions hτ hMobile
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : 0 < ∑ i, y i := by
    change 0 < ∑ i, (x i - x 0)
    rw [hFirst]
    positivity
  have hle : (∑ i, y i ^ 2) ≤ y (Fin.last n) * (∑ i, y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : 0 ≤ y i := sub_nonneg.mpr (hPositions.monotone (Fin.zero_le i))
    have hi : y i ≤ y (Fin.last n) :=
      sub_le_sub_right (hPositions.monotone (Fin.le_last i)) _
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hi hi0
  change (∑ i, y i ^ 2) = _ at hSecond
  rw [hSecond] at hle
  exact (mul_le_mul_iff_of_pos_right hsum).1 hle

end Coelestis.Elasticity
