import Coelestis.Organic.KineticResolution

/-!
# Tests for OR-09 · Kinetic resolution (Kagan–Fiaud)

1. **The hypotheses can hold together** (the statements are not vacuous): with `k_F = 2`,
   `k_S = 1` (selectivity `s = 2`), the trajectories `x_F t = e^{−2t}`, `x_S t = e^{−t}` and the
   products `p_F t = 1 − e^{−2t}`, `p_S t = 1 − e^{−t}` satisfy every hypothesis of the three
   theorems (racemic start `x_F 0 = x_S 0 = 1`).
2. **Known answer (definitions)**: when `t = ln 2`, `x_F = 1/4` and `x_S = 1/2` remain of an
   initial `1 + 1`, so the conversion is `C = 5/8` and the substrate `ee` is `1/3`; the products
   are `3/4` and `1/2`, so the product `ee` is `1/5`.
3. **Known answer (Kagan–Fiaud)**: for these values `ln[(1 − C)(1 − ee)] / ln[(1 − C)(1 + ee)]
   = ln(1/4)/ln(1/2) = 2 = s`, and `ee_S (1 − C)/C = (1/3)(3/8)/(5/8) = 1/5 = ee_P`, agreeing
   with the theorems.
-/

namespace Coelestis.Organic.Test

open Real

/-- Fast enantiomer, `k_F = 2`. -/
private noncomputable def xF₀ (t : ℝ) : ℝ := exp (-(2 * t))
/-- Slow enantiomer, `k_S = 1`. -/
private noncomputable def xS₀ (t : ℝ) : ℝ := exp (-(1 * t))
/-- Product of the fast enantiomer. -/
private noncomputable def pF₀ (t : ℝ) : ℝ := 1 - exp (-(2 * t))
/-- Product of the slow enantiomer. -/
private noncomputable def pS₀ (t : ℝ) : ℝ := 1 - exp (-(1 * t))

private theorem hasDerivAt_decay (k x : ℝ) :
    HasDerivAt (fun s => exp (-(k * s))) (-(k * exp (-(k * x)))) x := by
  have h := ((hasDerivAt_id x).const_mul (-k)).exp
  have e : (fun s => exp (-(k * s))) = fun s => exp (-k * id s) := by
    funext s; simp
  rw [e]
  convert h using 1
  simp; ring

private theorem hF₀ : ∀ t, HasDerivAt xF₀ (-(2 * xF₀ t)) t := fun t => hasDerivAt_decay 2 t
private theorem hS₀ : ∀ t, HasDerivAt xS₀ (-(1 * xS₀ t)) t := fun t => hasDerivAt_decay 1 t
private theorem hpF₀ : ∀ t, HasDerivAt pF₀ (2 * xF₀ t) t := fun t => by
  have h := (hF₀ t).const_sub 1
  rw [neg_neg] at h
  exact h
private theorem hpS₀ : ∀ t, HasDerivAt pS₀ (1 * xS₀ t) t := fun t => by
  have h := (hS₀ t).const_sub 1
  rw [neg_neg] at h
  exact h

/-- Test 1: the hypotheses of all three theorems hold together. -/
example : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (∀ t, HasDerivAt xF₀ (-(2 * xF₀ t)) t) ∧
    (∀ t, HasDerivAt xS₀ (-(1 * xS₀ t)) t) ∧ (∀ t, HasDerivAt pF₀ (2 * xF₀ t) t) ∧
    (∀ t, HasDerivAt pS₀ (1 * xS₀ t) t) ∧ pF₀ 0 = 0 ∧ pS₀ 0 = 0 ∧ xF₀ 0 = xS₀ 0 ∧ 0 < xF₀ 0 :=
  ⟨by norm_num, by norm_num, hF₀, hS₀, hpF₀, hpS₀, by simp [pF₀], by simp [pS₀],
    by simp [xF₀, xS₀], by simp [xF₀]⟩

private theorem xF₀_log2 : xF₀ (log 2) = 1 / 4 := by
  rw [xF₀, show -(2 * log 2) = log (1 / 4) by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]; ring,
    exp_log (by norm_num)]

private theorem xS₀_log2 : xS₀ (log 2) = 1 / 2 := by
  rw [xS₀, one_mul, ← log_inv, exp_log (by norm_num)]; norm_num

/-- Test 2: conversion `5/8` and substrate `ee` `1/3` at `t = ln 2`. -/
example : conversion (xF₀ 0) (xF₀ (log 2)) (xS₀ (log 2)) = 5 / 8 ∧
    enantiomericExcess (xS₀ (log 2)) (xF₀ (log 2)) = 1 / 3 ∧
    enantiomericExcess (pF₀ (log 2)) (pS₀ (log 2)) = 1 / 5 := by
  have hp : pF₀ (log 2) = 1 - xF₀ (log 2) := rfl
  have hq : pS₀ (log 2) = 1 - xS₀ (log 2) := rfl
  rw [hp, hq, xF₀_log2, xS₀_log2]
  simp only [conversion, enantiomericExcess, xF₀]
  norm_num

/-- Test 3a: the Kagan–Fiaud quotient for these values is the selectivity `2`. -/
example : log ((1 - 5 / 8) * (1 - 1 / 3)) / log ((1 - 5 / 8) * (1 + 1 / 3)) = (2 : ℝ) := by
  rw [show ((1 : ℝ) - 5 / 8) * (1 - 1 / 3) = (1 / 2) ^ 2 by norm_num,
    show ((1 : ℝ) - 5 / 8) * (1 + 1 / 3) = 1 / 2 by norm_num, log_pow]
  have : log (1 / 2 : ℝ) ≠ 0 := by
    rw [one_div, log_inv]; exact neg_ne_zero.mpr (log_pos (by norm_num)).ne'
  field_simp
  norm_num

/-- Test 3b: the theorem, applied to this trajectory at `t = ln 2`, returns `s = 2`. -/
example : (2 : ℝ) / 1 =
    log ((1 - conversion (xF₀ 0) (xF₀ (log 2)) (xS₀ (log 2))) *
        (1 - enantiomericExcess (xS₀ (log 2)) (xF₀ (log 2)))) /
      log ((1 - conversion (xF₀ 0) (xF₀ (log 2)) (xS₀ (log 2))) *
        (1 + enantiomericExcess (xS₀ (log 2)) (xF₀ (log 2)))) :=
  kineticResolution_selectivity (by norm_num) (by norm_num) hF₀ hS₀
    (by simp [xF₀, xS₀]) (by simp [xF₀])
    (log_pos (by norm_num))

/-- Test 3c: the product-`ee` formula `ee_S (1 − C)/C` gives `1/5` for these values. -/
example : (1 / 3 : ℝ) * (1 - 5 / 8) / (5 / 8) = 1 / 5 := by norm_num

end Coelestis.Organic.Test
