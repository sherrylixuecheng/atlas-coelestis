import Coelestis.Nonequilibrium.GallavottiCohen
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests for NE-15 · Gallavotti–Cohen symmetry of the tilted generator

1. **The hypotheses can hold together**: a two-state chain with rates `a, b > 0` is a `QMatrix`
   with both rates of the pair positive, so `tiltedGenerator_apply_of_pos` applies.
2. **Known answer (two states)**: `L_λ = !![−a, a^(1−λ) b^λ; b^(1−λ) a^λ, −b]`, its transpose is
   `L_{1−λ}`, and its characteristic polynomial is `X² + (a+b) X` for every `λ`: eigenvalues `0` and
   `−(a+b)`. A two-state chain is always in detailed balance, so `e(λ) = 0` for all `λ`.
3. **Known answer (three-state ring)**: rates `4` clockwise and `1` counter-clockwise. The constant
   vector is an eigenvector of `L_λ` with eigenvalue `4^(1−λ) + 4^λ − 5`, which is symmetric under
   `λ ↔ 1 − λ`, equals `0` at `λ = 0` and `−1` at `λ = 1/2`: the tilt genuinely changes the spectrum
   of a driven chain.
-/

namespace Coelestis.Nonequilibrium.Test

open Ripple.CTMC Matrix Polynomial
open scoped Matrix

/-- Two states: rate `a` from `0` to `1`, rate `b` back. -/
def twoState (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : QMatrix (Fin 2) where
  rate := ![![-a, a], ![b, -b]]
  rate_nonneg := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all
  rate_diag := by
    intro s; fin_cases s <;> simp [Finset.sum_filter, Fin.sum_univ_two]

/-- Test 1: with `a, b > 0` both rates of the pair are positive, and the tilt is
`a · exp(−λ log (a/b))`. -/
example (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tiltedGenerator (twoState a b ha.le hb.le) s 0 1 = a * Real.exp (-s * Real.log (a / b)) :=
  tiltedGenerator_apply_of_pos _ s (by decide) ha hb

theorem twoState_tilted (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tiltedGenerator (twoState a b ha hb) s =
      !![-a, a ^ (1 - s) * b ^ s; b ^ (1 - s) * a ^ s, -b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tiltedGenerator, twoState]

/-- Test 2a: the explicit symmetry `L_λᵀ = L_{1−λ}` for two states. -/
example (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![-a, a ^ (1 - s) * b ^ s; b ^ (1 - s) * a ^ s, -b] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![-a, a ^ (1 - (1 - s)) * b ^ (1 - s); b ^ (1 - (1 - s)) * a ^ (1 - s), -b] := by
  rw [← twoState_tilted a b s ha hb, ← twoState_tilted a b (1 - s) ha hb,
    tiltedGenerator_transpose]

/-- Test 2b: for positive rates the characteristic polynomial is `X² + (a+b) X` for every `λ`,
so the eigenvalues are `0` and `−(a+b)` on both sides of `λ ↔ 1 − λ`. -/
theorem twoState_charpoly (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (tiltedGenerator (twoState a b ha.le hb.le) s).charpoly = X ^ 2 + C (a + b) * X := by
  have hprod : a ^ (1 - s) * b ^ s * (b ^ (1 - s) * a ^ s) = a * b := by
    have h1 : a ^ (1 - s) * a ^ s = a := by
      rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
    have h2 : b ^ s * b ^ (1 - s) = b := by
      rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one]
    calc a ^ (1 - s) * b ^ s * (b ^ (1 - s) * a ^ s)
        = (a ^ (1 - s) * a ^ s) * (b ^ s * b ^ (1 - s)) := by ring
      _ = a * b := by rw [h1, h2]
  rw [twoState_tilted, charpoly_fin_two, trace_fin_two_of, det_fin_two_of, hprod]
  simp only [neg_mul_neg, sub_self, map_zero, add_zero, map_add, map_neg]
  ring

example (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (tiltedGenerator (twoState a b ha.le hb.le) s).charpoly =
      (tiltedGenerator (twoState a b ha.le hb.le) (1 - s)).charpoly := by
  rw [twoState_charpoly a b s ha hb, twoState_charpoly a b (1 - s) ha hb]

/-- `0` is a root and so is `−(a+b)`. -/
example (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((tiltedGenerator (twoState a b ha.le hb.le) s).charpoly).IsRoot 0 ∧
      ((tiltedGenerator (twoState a b ha.le hb.le) s).charpoly).IsRoot (-(a + b)) := by
  rw [twoState_charpoly a b s ha hb]
  refine ⟨by simp [IsRoot], ?_⟩
  simp only [IsRoot, eval_add, eval_pow, eval_mul, eval_C, eval_X]
  ring

/-- Three-state ring: rate `4` from `i` to `i+1`, rate `1` from `i` to `i−1`. -/
def ring3 : QMatrix (Fin 3) where
  rate := ![![-5, 4, 1], ![1, -5, 4], ![4, 1, -5]]
  rate_nonneg := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all
  rate_diag := by
    intro s; fin_cases s <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> norm_num

/-- The eigenvalue of `L_λ` on the constant vector for `ring3`. -/
noncomputable def ring3Eig (s : ℝ) : ℝ := (4 : ℝ) ^ (1 - s) + (4 : ℝ) ^ s - 5

/-- Test 3a: the constant vector is an eigenvector of `L_λ` with eigenvalue `ring3Eig λ`. -/
theorem ring3_eigen (s : ℝ) :
    tiltedGenerator ring3 s *ᵥ (fun _ => 1) = ring3Eig s • (fun _ => (1 : ℝ)) := by
  ext i
  fin_cases i <;>
    simp [tiltedGenerator, ring3, ring3Eig, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Test 3b: the eigenvalue is symmetric, `0` at `λ = 0` and `−1` at `λ = 1/2`. -/
example (s : ℝ) : ring3Eig s = ring3Eig (1 - s) := by
  simp only [ring3Eig, sub_sub_cancel]; ring

example : ring3Eig 0 = 0 ∧ ring3Eig (1 / 2) = -1 := by
  have h : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · simp [ring3Eig]; norm_num
  · simp only [ring3Eig]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h]; norm_num

end Coelestis.Nonequilibrium.Test
