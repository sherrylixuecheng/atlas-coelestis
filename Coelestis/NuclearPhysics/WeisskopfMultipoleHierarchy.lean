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

Catalogue id: NP-11. Proof by GPT-6.2 Sol medium.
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
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hFactorial : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ + 1)
  have hPowIndex : 2 * (ℓ + 1) = 2 * ℓ + 2 := by omega
  unfold weisskopfElectricReduced
  rw [show 2 * (ℓ + 1) + 1 = (2 * ℓ + 1) + 2 by omega, Nat.doubleFactorial_add_two, hPowIndex,
    pow_add]
  push_cast
  field_simp <;> ring

/-- Each additional unit of multipole order costs at least a factor `x² / 25`. -/
theorem weisskopf_electric_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    weisskopfElectricReduced (ℓ + 1) x ≤ x ^ 2 / 25 * weisskopfElectricReduced ℓ x := by
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := zero_lt_one.trans_le hℓR
  have hA0 : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 := by positivity
  have hA1 : (ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hB0 : 0 ≤ ((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4) := by positivity
  have hB1 : ((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have hAB : (ℓ : ℝ) * ((ℓ : ℝ) + 2) / ((ℓ : ℝ) + 1) ^ 2 *
      (((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4)) ^ 2 ≤ 1 := by
    have hBsq : (((ℓ : ℝ) + 3) / ((ℓ : ℝ) + 4)) ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
    simpa using mul_le_mul hA1 hBsq (sq_nonneg _) zero_le_one
  have hDen : (25 : ℝ) ≤ (2 * (ℓ : ℝ) + 3) ^ 2 := by
    have h : (5 : ℝ) ≤ 2 * (ℓ : ℝ) + 3 := by linarith
    calc
      25 = (5 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hRate : 0 ≤ weisskopfElectricReduced ℓ x := by
    unfold weisskopfElectricReduced
    rw [pow_mul]
    positivity
  rw [weisskopf_electric_ratio hℓ]
  apply mul_le_mul_of_nonneg_right _ hRate
  calc
    _ ≤ 1 * (x ^ 2 / (2 * (ℓ : ℝ) + 3) ^ 2) :=
      mul_le_mul_of_nonneg_right hAB (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hDen

/-- Geometric suppression of all higher electric multipoles. -/
theorem weisskopf_electric_hierarchy {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) (n : ℕ) :
    weisskopfElectricReduced (ℓ + n) x ≤ (x ^ 2 / 25) ^ n * weisskopfElectricReduced ℓ x := by
  let q : ℝ := x ^ 2 / 25
  have hq : 0 ≤ q := by dsimp [q]; positivity
  change weisskopfElectricReduced (ℓ + n) x ≤ q ^ n * weisskopfElectricReduced ℓ x
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      weisskopfElectricReduced (ℓ + (n + 1)) x ≤ q * weisskopfElectricReduced (ℓ + n) x :=
        weisskopf_electric_step (show 1 ≤ ℓ + n by omega) x
      _ ≤ q * (q ^ n * weisskopfElectricReduced ℓ x) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ]; ring

end Coelestis.NuclearPhysics
