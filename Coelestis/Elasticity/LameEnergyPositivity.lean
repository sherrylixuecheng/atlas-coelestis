import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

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
Catalogue id: EA-18. Proof by GPT-6.2 Sol medium.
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
  have hDiag := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ε i i)
  simp only [Finset.card_univ, Fintype.card_fin] at hDiag
  refine hDiag.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by positivity))
  exact Finset.single_le_sum (fun j _ => sq_nonneg (ε i j)) (Finset.mem_univ i)

/-- Sufficiency: `0 ≤ mu` and `0 ≤ n lam + 2 mu` give a nonnegative density. -/
theorem lameStrainEnergy_nonneg {n : ℕ} {lam mu : ℝ} (hn : 0 < n) (hmu : 0 ≤ mu)
    (hBulk : 0 ≤ n * lam + 2 * mu) (ε : Fin n → Fin n → ℝ) :
    0 ≤ lameStrainEnergy lam mu ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hTrace := trace_sq_le ε
  have hMatrix : 0 ≤ ∑ i, ∑ j, ε i j ^ 2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (ε i j)
  by_cases hLam : 0 ≤ lam
  · unfold lameStrainEnergy
    positivity
  · have hTerm := mul_le_mul_of_nonpos_left hTrace (le_of_not_ge hLam)
    have hBulkTerm := mul_nonneg hBulk hMatrix
    unfold lameStrainEnergy
    linarith only [hTerm, hBulkTerm,
      show n * lam * (∑ i, ∑ j, ε i j ^ 2) = lam * (n * ∑ i, ∑ j, ε i j ^ 2) by ring]

/-- Energy density of the unit dilatation. -/
theorem lameStrainEnergy_dilatation (n : ℕ) (lam mu : ℝ) :
    lameStrainEnergy lam mu (fun i j : Fin n => if i = j then 1 else 0) =
      n * (n * lam + 2 * mu) / 2 := by
  classical
  unfold lameStrainEnergy
  have hRow (i : Fin n) : (∑ j, (if i = j then (1 : ℝ) else 0) ^ 2) = 1 := by
    simp
  simp [hRow, nsmul_eq_mul]
  ring

/-- Energy density of the unit symmetric shear in the first two directions. -/
theorem lameStrainEnergy_shear (n : ℕ) (lam mu : ℝ) :
    lameStrainEnergy lam mu (fun i j : Fin (n + 2) =>
      (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) = 2 * mu := by
  classical
  let shear (i j : Fin (n + 2)) : ℝ :=
    (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0)
  have hTrace (i : Fin (n + 2)) : shear i i = 0 := by
    have h : (0 : Fin (n + 2)) ≠ 1 := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp at hv
    have hn₀ : ¬ (i = 0 ∧ i = 1) := fun hi => h (hi.1.symm.trans hi.2)
    have hn₁ : ¬ (i = 1 ∧ i = 0) := fun hi => h (hi.2.symm.trans hi.1)
    simp [shear, hn₀, hn₁]
  have hRow (i : Fin (n + 2)) : ∑ j, shear i j ^ 2 =
      (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
    by_cases h₀ : i = 0
    · subst i
      simp [shear]
    · by_cases h₁ : i = 1
      · subst i
        simp [shear]
      · simp [shear, h₀, h₁]
  change lameStrainEnergy lam mu shear = 2 * mu
  unfold lameStrainEnergy
  simp only [hTrace, hRow, Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_div, zero_add, Finset.sum_add_distrib]
  simp
  ring

/-- **Pointwise positivity criterion** in dimension at least two. -/
theorem lameStrainEnergy_nonneg_iff (n : ℕ) (lam mu : ℝ) :
    (∀ ε : Fin (n + 2) → Fin (n + 2) → ℝ, (∀ i j, ε i j = ε j i) → 0 ≤ lameStrainEnergy lam mu ε) ↔
      0 ≤ mu ∧ 0 ≤ ((n + 2 : ℕ) : ℝ) * lam + 2 * mu := by
  constructor
  · intro h
    have hShear := h (fun i j =>
      (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0))
      (fun i j => by
        change (if i = 0 ∧ j = 1 then (1 : ℝ) else 0) + (if i = 1 ∧ j = 0 then 1 else 0) =
          (if j = 0 ∧ i = 1 then 1 else 0) + (if j = 1 ∧ i = 0 then 1 else 0)
        have h₁ : (j = 0 ∧ i = 1) ↔ (i = 1 ∧ j = 0) := and_comm
        have h₂ : (j = 1 ∧ i = 0) ↔ (i = 0 ∧ j = 1) := and_comm
        simp only [h₁, h₂]
        exact add_comm _ _)
    have hDil := h (fun i j => if i = j then 1 else 0)
      (fun i j => by simp only [eq_comm])
    rw [lameStrainEnergy_shear] at hShear
    rw [lameStrainEnergy_dilatation] at hDil
    refine ⟨by linarith, ?_⟩
    have hDim : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith only [hDil]) hDim
  · rintro ⟨hmu, hBulk⟩ ε _
    exact lameStrainEnergy_nonneg (by omega) hmu hBulk ε

/-- The clamped-problem conditions `mu > 0`, `lam + mu ≥ 0` do not give a nonnegative density in
three dimensions. -/
theorem lameStrainEnergy_clamped_conditions_insufficient :
    ∃ lam mu : ℝ, 0 < mu ∧ 0 ≤ lam + mu ∧
      ∃ ε : Fin 3 → Fin 3 → ℝ, (∀ i j, ε i j = ε j i) ∧ lameStrainEnergy lam mu ε < 0 := by
  refine ⟨-1, 1, by norm_num, by norm_num, fun i j => if i = j then 1 else 0,
    fun i j => by simp only [eq_comm], ?_⟩
  rw [lameStrainEnergy_dilatation]
  norm_num

end Coelestis.Elasticity
