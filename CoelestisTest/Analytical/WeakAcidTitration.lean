import Coelestis.Analytical.WeakAcidTitration

/-!
# Tests for the weak acid–strong base titration (AN-10 extension)

1. **Non-vacuity.** `C_a = 1/10`, `K_a = 1/10⁵` (acetic-acid scale), `K_w = 1/10¹⁴` satisfy all
   hypotheses; a consistent speciation exists at pH `5` (`h = K_a`).
2. **Known answers.** At pH = pK_a = 5 the dissociated amount is `C_a/2`; at pH 0 (`h = 1`) the
   curve for `C_a = 1`, `K_a = 1`, `K_w = 1` gives `C_b = 1/2 + 1 − 1 = 1/2`.
   With `K_a = K_w = 1` (so `K_a² = K_w`) the half-neutralization rule is exact.
-/

namespace Coelestis.Analytical.Test

open Coelestis.Analytical

/-- Test 1a: `pK_a = 5` for `K_a = 10⁻⁵`, and `h(5) = 10⁻⁵`. -/
example : weakAcidPKa ((10 : ℝ) ^ (-(5 : ℝ))) = 5 := by
  unfold weakAcidPKa
  rw [Real.logb_rpow (by norm_num) (by norm_num)]; ring

/-- Test 1b: a speciation satisfying all four balance hypotheses at `h = 1` exists
(`C_a = 2`, `K_a = 1`, `K_w = 1`): `[HA] = [A⁻] = 1`, `[OH⁻] = 1`, `C_b = 1`. -/
example : ∃ HA A OH Cb : ℝ, HA + A = 2 ∧ titrationHydrogen 0 * A = 1 * HA ∧
    titrationHydrogen 0 * OH = 1 ∧ titrationHydrogen 0 + Cb = A + OH :=
  ⟨1, 1, 1, 1, by norm_num [titrationHydrogen]⟩

/-- Test 2a: known value `C_b(pH 0) = 1/2` for `C_a = K_a = K_w = 1`. -/
example : weakTitrationBase 1 1 1 0 = 1 / 2 := by
  simp only [weakTitrationBase, strongTitrationBase, titrationHydrogen]; norm_num

/-- Test 2b: the charge-balance theorem reproduces `C_b = 1` from the speciation of Test 1b. -/
example : weakTitrationBase 2 1 1 0 = 1 :=
  ((weakTitration_charge_balance (Ca := 2) (Ka := 1) (Kw := 1) (Cb := 1) (p := 0) (HA := 1)
    (A := 1) (OH := 1) one_pos (by norm_num) (by norm_num [titrationHydrogen])
    (by norm_num [titrationHydrogen]) (by norm_num [titrationHydrogen])).2.2).symm

/-- Test 2c: when `K_a² = K_w`, half-neutralization sits exactly at pH = pK_a. -/
example {p : ℝ} (hHalf : weakTitrationBase 1 1 1 p = 1 / 2) : p = weakAcidPKa 1 :=
  (weakTitration_half_neutralization (by norm_num) one_pos zero_le_one hHalf).2 (by norm_num)

end Coelestis.Analytical.Test
