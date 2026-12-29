import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Fourier kinetic bounds for periodic Schrödinger graphs

The two estimates occur as proof arguments of the Bravais graph
Hamiltonian and its domain inclusion. The proof and statement trees
therefore use the same definitions and the same proof witnesses.
-/

set_option autoImplicit false
open scoped Classical

namespace Coelestis.SolidElectronic

/-- Inhomogeneous squared reciprocal-coordinate weight. -/
noncomputable def wannierKineticWeight {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  1 + ∑ j, (n j : ℝ)^2

private lemma wannier_kinetic_weight_pos {d : ℕ} (n : Fin d → ℤ) : 0 < wannierKineticWeight n := by
  unfold wannierKineticWeight
  positivity

private lemma wannier_kinetic_weight_one_le {d : ℕ} (n : Fin d → ℤ) : 1 ≤ wannierKineticWeight n := by
  unfold wannierKineticWeight
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (n j : ℝ))

private lemma wannier_product_summable (w : ℤ → ℝ) (hw : Summable w) :
    ∀ d : ℕ, Summable (fun n : Fin d → ℤ => ∏ j, w (n j)) := by
  intro d
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    apply e.summable_iff.mp
    have h := summable_mul_of_summable_norm hw.norm ih.norm
    convert h using 1
    funext n
    change (∏ j : Fin (d + 1), w (Fin.cons (α := fun _ : Fin (d + 1) => ℤ) n.1 n.2 j)) = _
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- The inverse square of a quadratic kinetic weight is summable in
physical dimension at most three. -/
theorem wannier_kinetic_weight_inverse_square_summable {d : ℕ} (hd : d ≤ 3) :
    Summable (fun n : Fin d → ℤ => (wannierKineticWeight n)⁻¹ ^ 2) := by
  let p : ℝ := 4 / 3
  let w (n : ℤ) := 1 / (|(n : ℝ)| + 1) ^ p
  have hAbsNat : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ p) :=
    (Real.summable_one_div_nat_add_rpow 1 p).mpr (by dsimp [p]; norm_num)
  have hNat (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  have hNat' (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by positivity)
  have hw : Summable w := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa only [w, hNat, hNat', Int.cast_natCast, Int.cast_neg, abs_neg] using hAbsNat
  have hProd := (wannier_product_summable w hw d).mul_left 4
  apply hProd.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  let S := wannierKineticWeight n
  have hS : 1 ≤ S := wannier_kinetic_weight_one_le n
  have hS₀ : 0 < S := wannier_kinetic_weight_pos n
  let B := Real.sqrt (2 * S)
  have hB : 1 ≤ B := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hCoord (j : Fin d) : |(n j : ℝ)| + 1 ≤ B := by
    have hj : (n j : ℝ)^2 ≤ ∑ k, (n k : ℝ)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (n k : ℝ)) (Finset.mem_univ j)
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hs := sq_nonneg (|(n j : ℝ)| - 1)
    dsimp [S, wannierKineticWeight] at *
    nlinarith only [hj, hs, sq_abs (n j : ℝ)]
  have hProdBound : (∏ j : Fin d, (|(n j : ℝ)| + 1) ^ p) ≤ (B ^ p) ^ d := by
    calc
      _ ≤ ∏ _ : Fin d, B ^ p := by
        apply Finset.prod_le_prod₀ (fun j _ => by positivity)
        exact fun j _ => Real.rpow_le_rpow (by positivity) (hCoord j) (by norm_num [p])
      _ = _ := by simp
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hPow : (B ^ p) ^ d ≤ 4 * S^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB₀]
    have he : p * (d : ℝ) ≤ 4 := by
      have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
      dsimp [p]
      linarith
    calc
      _ ≤ B ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB he
      _ = 4 * S^2 := by
        rw [Real.rpow_ofNat]
        calc
          B^4 = (B^2)^2 := by ring
          _ = _ := by rw [show B^2 = 2 * S from Real.sq_sqrt (by positivity)]; ring
  have hPos : 0 < ∏ j : Fin d, (|(n j : ℝ)| + 1) ^ p := by positivity
  change S⁻¹ ^ 2 ≤ 4 * ∏ j : Fin d, w (n j)
  simp only [w, one_div, Finset.prod_inv_distrib, inv_pow]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hPos).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hS₀)]
  exact hProdBound.trans hPow

/-- The map contains the reciprocal (2π) normalization. Its columns
need not be orthogonal. -/
noncomputable def wannierBravaisReciprocal {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (n : Fin d → ℤ) : Fin d → ℝ :=
  B (fun j => (n j : ℝ))

private lemma bravais_norm_sq_le {d : ℕ} (x : Fin d → ℝ) :
    ‖x‖^2 ≤ ∑ j, (x j)^2 := by
  have hsum : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnorm : ‖x‖ ≤ Real.sqrt (∑ j, (x j)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hsum]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  simpa only [Real.sq_sqrt hsum] using
    (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).mpr hnorm

private lemma bravais_sum_sq_le {d : ℕ} (x : Fin d → ℝ) :
    (∑ j, (x j)^2) ≤ (d : ℝ) * ‖x‖^2 := by
  calc
    _ ≤ ∑ _j : Fin d, ‖x‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl j
      rw [Real.norm_eq_abs] at h
      have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr h
      simpa only [sq_abs] using hsq
    _ = _ := by simp [nsmul_eq_mul]

/-- The squared norm of the invertible reciprocal map has a positive lower
bound relative to the integer-coordinate quadratic form. -/
theorem wannier_bravais_reciprocal_coercive {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : Fin d → ℤ,
      c * (∑ j, (n j : ℝ)^2) ≤ ∑ j, (wannierBravaisReciprocal B n j)^2 := by
  let D : ℝ := 1 + (d : ℝ) * ‖B.symm.toContinuousLinearMap‖^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  intro n
  let x : Fin d → ℝ := fun j => (n j : ℝ)
  let y := B x
  have hxy : ‖x‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖y‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, y, B.symm_apply_apply] using
      B.symm.toContinuousLinearMap.le_opNorm y
  have hsq := (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (norm_nonneg _) (norm_nonneg y))).mpr hxy
  rw [mul_pow] at hsq
  have hY := bravais_norm_sq_le y
  have hbound : (∑ j, (x j)^2) ≤ D * ∑ j, (y j)^2 := by
    calc
      _ ≤ (d : ℝ) * ‖x‖^2 := bravais_sum_sq_le x
      _ ≤ (d : ℝ) * (‖B.symm.toContinuousLinearMap‖^2 * ‖y‖^2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (d : ℝ) * ‖B.symm.toContinuousLinearMap‖^2 * (∑ j, (y j)^2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (sq_nonneg _)) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun j _ => sq_nonneg _)
        dsimp [D]
        linarith
  change D⁻¹ * (∑ j, (x j)^2) ≤ ∑ j, (y j)^2
  rw [mul_comm D⁻¹, ← div_eq_mul_inv]
  exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hbound)

/-- The reciprocal quadratic symbol also has the upper weighted bound
on the common graph domain. -/
theorem wannier_bravais_reciprocal_upper {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (n : Fin d → ℤ) :
    (∑ j, (wannierBravaisReciprocal B n j)^2) ≤
      ((d : ℝ) * ‖B.toContinuousLinearMap‖^2) * wannierKineticWeight n := by
  let x : Fin d → ℝ := fun j => (n j : ℝ)
  let y := B x
  have hxy : ‖y‖ ≤ ‖B.toContinuousLinearMap‖ * ‖x‖ := B.toContinuousLinearMap.le_opNorm x
  have hs := (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg _) (norm_nonneg x))).mpr hxy
  rw [mul_pow] at hs
  have hW : ‖x‖^2 ≤ wannierKineticWeight n := by
    exact (bravais_norm_sq_le x).trans (by unfold wannierKineticWeight; dsimp [x]; linarith)
  change (∑ j, (y j)^2) ≤ _
  calc
    _ ≤ (d : ℝ) * ‖y‖^2 := bravais_sum_sq_le y
    _ ≤ (d : ℝ) * (‖B.toContinuousLinearMap‖^2 * ‖x‖^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (sq_nonneg _)) (by positivity)

end Coelestis.SolidElectronic
