import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# EA-18 · Pointwise positivity of the isotropic elastic energy density

Theory: isotropic linear elasticity in `n ≥ 2` dimensions with Lamé constants `lam`, `mu`; the
energy density of a symmetric strain `ε` is `lam (tr ε)²/2 + mu Σ ε_ij²`.

Results. The density is nonnegative on every symmetric strain exactly when `0 ≤ mu` and
`0 ≤ n lam + 2 mu`. The conditions `mu > 0`, `lam + mu ≥ 0` under which the clamped problem is
well posed do not imply this for `n = 3`: `mu = 1`, `lam = -1` gives a negative density at the
unit dilatation. A stationary state of the Navier–Lamé equations with a traction-free part of the
boundary therefore need not be an energy minimizer under the clamped-problem conditions alone.

Proof idea: Cauchy–Schwarz on the diagonal, and the two test strains `1` and the simple shear.
Catalogue id: EA-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Finset

/-- Isotropic elastic energy density of the strain `ε` in `n` dimensions. -/
noncomputable def lameStrainEnergy {n : ℕ} (lam mu : ℝ) (ε : Fin n → Fin n → ℝ) : ℝ :=
  lam * (∑ i, ε i i) ^ 2 / 2 + mu * ∑ i, ∑ j, ε i j ^ 2

/-- Cauchy–Schwarz for the trace: `(tr ε)² ≤ n |ε|²`. -/
theorem trace_sq_le {n : ℕ} (ε : Fin n → Fin n → ℝ) :
    (∑ i, ε i i) ^ 2 ≤ n * ∑ i, ∑ j, ε i j ^ 2 := by
  have h₁ : (∑ i, ε i i) ^ 2 ≤ ((univ : Finset (Fin n)).card : ℝ) * ∑ i, ε i i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h₂ : ∑ i, ε i i ^ 2 ≤ ∑ i, ∑ j, ε i j ^ 2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => ε i j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  rw [card_univ, Fintype.card_fin] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n))

/-- Sufficiency: `0 ≤ mu` and `0 ≤ n lam + 2 mu` give a nonnegative density. -/
theorem lameStrainEnergy_nonneg {n : ℕ} {lam mu : ℝ} (hn : 0 < n) (hmu : 0 ≤ mu)
    (hBulk : 0 ≤ n * lam + 2 * mu) (ε : Fin n → Fin n → ℝ) :
    0 ≤ lameStrainEnergy lam mu ε := by
  have hTrace := trace_sq_le ε
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold lameStrainEnergy
  generalize (∑ i, ε i i) = τ at *
  generalize (∑ i, ∑ j, ε i j ^ 2) = Q at *
  have h₁ : mu * τ ^ 2 ≤ mu * (n * Q) := mul_le_mul_of_nonneg_left hTrace hmu
  have h₂ : 0 ≤ (n * lam + 2 * mu) * τ ^ 2 := mul_nonneg hBulk (sq_nonneg τ)
  have h₃ : 0 ≤ n * (lam * τ ^ 2 / 2 + mu * Q) := by linarith
  exact nonneg_of_mul_nonneg_right h₃ hnR

/-- Energy density of the unit dilatation. -/
theorem lameStrainEnergy_dilatation (n : ℕ) (lam mu : ℝ) :
    lameStrainEnergy lam mu (fun i j : Fin n => if i = j then 1 else 0) =
      n * (n * lam + 2 * mu) / 2 := by
  unfold lameStrainEnergy
  simp
  ring

/-- Energy density of the unit symmetric shear in the first two directions. -/
theorem lameStrainEnergy_shear (n : ℕ) (lam mu : ℝ) :
    lameStrainEnergy lam mu (fun i j : Fin (n + 2) =>
      (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) = 2 * mu := by
  have hTrace : ∑ i : Fin (n + 2),
      ((if i = 0 ∧ i = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ i = 0 then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro i _
    have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    have h₁ : ¬ (i = 0 ∧ i = 1) := fun h => h01 (h.1.symm.trans h.2)
    have h₂ : ¬ (i = 1 ∧ i = 0) := fun h => h01 (h.2.symm.trans h.1)
    rw [if_neg h₁, if_neg h₂, add_zero]
  have hSq : ∀ i j : Fin (n + 2),
      ((if i = 0 ∧ j = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) ^ 2 =
        (if i = 0 then 1 else 0) * (if j = 1 then 1 else 0) +
          (if i = 1 then 1 else 0) * (if j = 0 then 1 else 0) := by
    intro i j
    have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj : j = 1 <;> simp [hj]
    · by_cases hi1 : i = 1
      · subst hi1
        by_cases hj : j = 0 <;> simp [hj]
      · simp [hi0, hi1]
  have hOne : ∀ a : Fin (n + 2), ∑ i : Fin (n + 2), (if i = a then (1 : ℝ) else 0) = 1 :=
    fun a => by simp
  have hTotal : ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      ((if i = 0 ∧ j = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) ^ 2 = 2 := by
    simp_rw [hSq, sum_add_distrib]
    rw [← sum_mul_sum, ← sum_mul_sum, hOne, hOne]
    norm_num
  change lam * (∑ i : Fin (n + 2),
      ((if i = 0 ∧ i = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ i = 0 then 1 else 0))) ^ 2 / 2 +
    mu * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      ((if i = 0 ∧ j = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) ^ 2 = 2 * mu
  rw [hTrace, hTotal]
  ring

/-- **Pointwise positivity criterion** in dimension at least two. -/
theorem lameStrainEnergy_nonneg_iff (n : ℕ) (lam mu : ℝ) :
    (∀ ε : Fin (n + 2) → Fin (n + 2) → ℝ, (∀ i j, ε i j = ε j i) → 0 ≤ lameStrainEnergy lam mu ε) ↔
      0 ≤ mu ∧ 0 ≤ ((n + 2 : ℕ) : ℝ) * lam + 2 * mu := by
  constructor
  · intro h
    constructor
    · have hShear := h (fun i j : Fin (n + 2) =>
        (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) (fun i j => by
          dsimp only
          rw [add_comm]
          congr 1 <;> simp only [and_comm])
      rw [lameStrainEnergy_shear] at hShear
      linarith
    · have hDil := h (fun i j : Fin (n + 2) => if i = j then 1 else 0)
        (fun i j => by simp only [eq_comm])
      rw [lameStrainEnergy_dilatation] at hDil
      have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hProd : 0 ≤ ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * lam + 2 * mu) := by linarith
      exact nonneg_of_mul_nonneg_right hProd hn
  · rintro ⟨hmu, hBulk⟩ ε _
    exact lameStrainEnergy_nonneg (Nat.succ_pos _) hmu hBulk ε

/-- The clamped-problem conditions `mu > 0`, `lam + mu ≥ 0` do not give a nonnegative density in
three dimensions. -/
theorem lameStrainEnergy_clamped_conditions_insufficient :
    ∃ lam mu : ℝ, 0 < mu ∧ 0 ≤ lam + mu ∧
      ∃ ε : Fin 3 → Fin 3 → ℝ, (∀ i j, ε i j = ε j i) ∧ lameStrainEnergy lam mu ε < 0 := by
  refine ⟨-1, 1, one_pos, by norm_num, fun i j => if i = j then 1 else 0,
    fun i j => by simp only [eq_comm], ?_⟩
  rw [lameStrainEnergy_dilatation]
  norm_num

end Coelestis.Elasticity
