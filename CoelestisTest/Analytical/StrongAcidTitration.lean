import Coelestis.Analytical.StrongAcidTitration
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Tests for the strong acid–strong base titration curve

1. **Known answer**: `h = 1` at pH 0, and the equivalence pH of `K_w = 10⁻¹⁴` is 7.
2. **Known answer**: with `K_w = 1` the equivalence pH is 0, the added base there equals `C_a`,
   and the buffer capacity there is `2 ln 10 = 2 ln 10 · √1`.
3. **The hypotheses of the headline hold together**: for `C_a = 1`, `K_w = 1` the function
   `f c = arsinh((c − 1)/2) / ln 10` satisfies `C_b(f c) = c` for every `c`.

4. **The theorems on these data**: the equivalence-point characterization, the capacity minimum
   and the headline slope theorem, applied to the explicit curve of item 3.
-/

set_option autoImplicit false

namespace CoelestisTest.Analytical

open Coelestis.Analytical Real

private theorem hydrogen_at_pH_zero : titrationHydrogen 0 = 1 := by
  simp [titrationHydrogen]

private theorem equivalencePH_water : titrationEquivalencePH ((10 : ℝ) ^ (-14 : ℝ)) = 7 := by
  unfold titrationEquivalencePH
  rw [Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

private theorem equivalencePH_unit : titrationEquivalencePH 1 = 0 := by
  simp [titrationEquivalencePH]

private theorem base_at_equivalence_unit (Ca : ℝ) : strongTitrationBase Ca 1 0 = Ca := by
  simp [strongTitrationBase, titrationHydrogen]

private theorem capacity_at_equivalence_unit :
    strongTitrationCapacity 1 0 = 2 * Real.log 10 * Real.sqrt 1 := by
  simp [strongTitrationCapacity, titrationHydrogen]
  ring

/-- Non-vacuity of the headline: an explicit titration curve for `C_a = K_w = 1`
(`C_b(p) = 1 + 2 sinh(p ln 10)`). -/
private theorem titration_curve_witness (c : ℝ) :
    strongTitrationBase 1 1 (arsinh ((c - 1) / 2) / Real.log 10) = c := by
  have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hh : titrationHydrogen (arsinh ((c - 1) / 2) / Real.log 10)
      = Real.exp (-arsinh ((c - 1) / 2)) := by
    unfold titrationHydrogen
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  have hs := sinh_arsinh ((c - 1) / 2)
  rw [Real.sinh_eq] at hs
  unfold strongTitrationBase
  rw [hh, Real.exp_neg, one_div, inv_inv]
  rw [Real.exp_neg] at hs
  linarith

private theorem headline_hypotheses_hold :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      ∀ c, strongTitrationBase 1 1 (arsinh ((c - 1) / 2) / Real.log 10) = c :=
  ⟨one_pos, one_pos, titration_curve_witness⟩

/-- `strongTitrationBase_eq_iff` at `K_w = 1`: the base equals `C_a` exactly at pH 0. -/
example : strongTitrationBase 1 1 0 = 1 :=
  (strongTitrationBase_eq_iff one_pos 0).mpr equivalencePH_unit.symm

/-- `strongTitrationCapacity_min` at `K_w = 1`: the minimal buffer capacity is `2 ln 10`, and it
is strictly smaller than the capacity at pH 1. -/
example : strongTitrationCapacity 1 0 = 2 * Real.log 10 ∧
    strongTitrationCapacity 1 0 < strongTitrationCapacity 1 1 := by
  obtain ⟨hmin, hlt⟩ := strongTitrationCapacity_min (Kw := 1) one_pos
  rw [equivalencePH_unit] at hmin hlt
  rw [Real.sqrt_one, mul_one] at hmin
  exact ⟨hmin, hlt 1 one_ne_zero⟩

/-- Headline theorem on the explicit curve (`C_a = K_w = 1`): the curve passes the equivalence
point at `c = C_a = 1`, i.e. `arsinh 0 / ln 10 = 0`, and the slope there is the largest. -/
example : arsinh ((1 - 1 : ℝ) / 2) / Real.log 10 = 0 ∧
    (strongTitrationCapacity 1 (arsinh ((3 - 1 : ℝ) / 2) / Real.log 10))⁻¹ <
      (strongTitrationCapacity 1 (arsinh ((1 - 1 : ℝ) / 2) / Real.log 10))⁻¹ := by
  have h := strongTitration_max_slope_at_equivalence
    (f := fun c => arsinh ((c - 1) / 2) / Real.log 10) one_pos one_pos titration_curve_witness
  exact ⟨h.1.trans equivalencePH_unit, h.2.2 3 (by norm_num)⟩

end CoelestisTest.Analytical
