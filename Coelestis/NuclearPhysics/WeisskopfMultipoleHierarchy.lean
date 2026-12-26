import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic

/-!
# NP-11 · Hierarchy of Weisskopf single-particle electric multipole rates

In units of `α ω` the uniform-density Weisskopf electric rate of order `ℓ ≥ 1` is
`W_ℓ(x) = 2(ℓ+1)/(ℓ ((2ℓ+1)!!)²) (3/(ℓ+3))² x^{2ℓ}` with `x = kR`. It combines the standard
multipole prefactor with the radial moment `3R^ℓ/(ℓ+3)` of NP-26. The module proves
`W_{ℓ+1} ≤ (x²/25) W_ℓ` for every `ℓ ≥ 1`, hence `W_{ℓ+n} ≤ (x²/25)^n W_ℓ`.

Assumptions: the rate formula is an input definition. Not covered: its derivation from the
nuclear charge current, magnetic multipoles, angular statistical factors, measured rates.

Proof sketch: the ratio is `[ℓ(ℓ+2)/(ℓ+1)²] [(ℓ+3)/(ℓ+4)]² x²/(2ℓ+3)²`, the two brackets are at
most one and `2ℓ+3 ≥ 5`.

Catalogue id: NP-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped Nat

/-- Weisskopf electric `2^ℓ`-pole rate divided by `α ω`, as a function of `x = kR`. -/
noncomputable def weisskopfElectricReduced (ℓ : ℕ) (x : ℝ) : ℝ :=
  2 * ((ℓ : ℝ) + 1) / ((ℓ : ℝ) * (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2) *
    (3 / ((ℓ : ℝ) + 3)) ^ 2 * x ^ (2 * ℓ)

/-- Exact ratio of consecutive Weisskopf electric multipole rates. -/
theorem weisskopf_electric_ratio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    weisskopfElectricReduced (ℓ + 1) x =
      ((ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 * (((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4)) ^ 2 *
        (x ^ 2 / (2 * (ℓ : ℝ) + 3) ^ 2)) * weisskopfElectricReduced ℓ x := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hFactorial : (((2 * (ℓ + 1) + 1)‼ : ℕ) : ℝ) =
      (2 * (ℓ : ℝ) + 3) * (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by
    rw [show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    push_cast
    ring
  have hPos : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ + 1)
  have hPow : x ^ (2 * (ℓ + 1)) = x ^ 2 * x ^ (2 * ℓ) := by
    rw [← pow_add]
    congr 1
    ring
  unfold weisskopfElectricReduced
  rw [hFactorial, hPow]
  generalize (((2 * ℓ + 1)‼ : ℕ) : ℝ) = F at hPos ⊢
  generalize x ^ (2 * ℓ) = X
  push_cast
  have h₁ : (ℓ : ℝ) + 1 + 1 = (ℓ : ℝ) + 2 := by ring
  have h₃ : (ℓ : ℝ) + 1 + 3 = (ℓ : ℝ) + 4 := by ring
  rw [h₁, h₃]
  field_simp

/-- Each additional unit of multipole order costs at least a factor `x² / 25`. -/
theorem weisskopf_electric_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    weisskopfElectricReduced (ℓ + 1) x ≤ x ^ 2 / 25 * weisskopfElectricReduced ℓ x := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hNonneg : 0 ≤ weisskopfElectricReduced ℓ x := by
    unfold weisskopfElectricReduced
    rw [pow_mul]
    positivity
  rw [weisskopf_electric_ratio hℓ x]
  refine mul_le_mul_of_nonneg_right ?_ hNonneg
  have hA : (ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hB : (((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4)) ^ 2 ≤ 1 := by
    have h : ((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact pow_le_one₀ (by positivity) h
  have hC : x ^ 2 / (2 * (ℓ : ℝ) + 3) ^ 2 ≤ x ^ 2 / 25 :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by nlinarith)
  have hAB : (ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 *
      (((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4)) ^ 2 ≤ 1 :=
    mul_le_one₀ hA (sq_nonneg _) hB
  calc
    _ ≤ 1 * (x ^ 2 / (2 * (ℓ : ℝ) + 3) ^ 2) :=
      mul_le_mul_of_nonneg_right hAB (by positivity)
    _ ≤ x ^ 2 / 25 := by rw [one_mul]; exact hC

/-- Geometric suppression of all higher electric multipoles. -/
theorem weisskopf_electric_hierarchy {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) (n : ℕ) :
    weisskopfElectricReduced (ℓ + n) x ≤ (x ^ 2 / 25) ^ n * weisskopfElectricReduced ℓ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ x ^ 2 / 25 * weisskopfElectricReduced (ℓ + n) x :=
        weisskopf_electric_step (hℓ.trans (Nat.le_add_right ℓ n)) x
      _ ≤ x ^ 2 / 25 * ((x ^ 2 / 25) ^ n * weisskopfElectricReduced ℓ x) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

end Coelestis.NuclearPhysics
