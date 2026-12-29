import Coelestis.RateTheory.InstantonSaddleContour

/-!
# RT-13 · `N`-dimensional Im F rate with the barrier contribution from the action: checks

Witness in two dimensions: the asymmetric double well of the one-dimensional checks in the first
coordinate plus a harmonic transverse mode, `f(x) = g(x₀) + x₁²` with `g(t) = 3t⁴ + 2t³ − 3t²`.
The global minimum is `(−1, 0)` (`f = −2`, Hessian `diag(18, 2)`), and the barrier saddle is
`(0, 0)` (`f = 0`, Hessian `diag(−6, 2)`, one negative eigenvalue) with eigenvectors the standard
basis. The entire continuation is `F(z) = g(z₀) + z₁²`. On the rotated contour
`z(y) = (−i y₀, y₁)` it equals `(3y₀⁴ + 3y₀² + y₁²) + i (2y₀³)`, so the integrand oscillates. The
rate theorem gives `Γ ~ √(36/12) e^{−2/ħ} = √3 e^{−2/ħ}`: the transverse mode has the same
frequency at the well and the barrier and cancels from the prefactor.

Known answers: the contour point `z(y) = (−i y₀, y₁)`; the real part of `F` on the contour; the
prefactor `√(det A/|det H|) = √3` and the barrier height `2`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory.Test

/-- Coordinate projection on `ℝ²`. -/
noncomputable def scPrj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Coordinate projection on `ℂ²`. -/
noncomputable def scPrjC (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

/-- The one-dimensional double well and its derivatives. -/
def scg (t : ℝ) : ℝ := 3 * t ^ 4 + 2 * t ^ 3 - 3 * t ^ 2
def scg' (t : ℝ) : ℝ := 12 * t ^ 3 + 6 * t ^ 2 - 6 * t
def scg'' (t : ℝ) : ℝ := 36 * t ^ 2 + 12 * t - 6

/-- Its entire continuation and derivative. -/
def scG (z : ℂ) : ℂ := 3 * z ^ 4 + 2 * z ^ 3 - 3 * z ^ 2
def scG' (z : ℂ) : ℂ := 12 * z ^ 3 + 6 * z ^ 2 - 6 * z

/-- The two-dimensional action, its derivative and second derivative. -/
def scf (x : Fin 2 → ℝ) : ℝ := scg (x 0) + x 1 ^ 2
noncomputable def scf' (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  scg' (x 0) • scPrj 0 + (2 * x 1) • scPrj 1
noncomputable def scf'' (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  (scg'' (x 0) • scPrj 0).smulRight (scPrj 0) + ((2 : ℝ) • scPrj 1).smulRight (scPrj 1)

/-- The continued action and its derivative. -/
def scF (z : Fin 2 → ℂ) : ℂ := scG (z 0) + z 1 ^ 2
noncomputable def scF' (z : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  scG' (z 0) • scPrjC 0 + (2 * z 1) • scPrjC 1

/-- Eigen-data of the barrier Hessian `diag(−6, 2)`. -/
def scv (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1
def scκ : Fin 2 → ℝ := ![-6, 2]

theorem scg_hasDerivAt (t : ℝ) : HasDerivAt scg (scg' t) t := by
  have h := (((hasDerivAt_pow 4 t).const_mul 3).add ((hasDerivAt_pow 3 t).const_mul 2)).sub
    ((hasDerivAt_pow 2 t).const_mul 3)
  convert h using 1
  · funext y; simp only [scg, Pi.add_apply, Pi.sub_apply]
  · simp only [scg']; norm_num; ring

theorem scg'_hasDerivAt (t : ℝ) : HasDerivAt scg' (scg'' t) t := by
  have h := (((hasDerivAt_pow 3 t).const_mul 12).add ((hasDerivAt_pow 2 t).const_mul 6)).sub
    ((hasDerivAt_id t).const_mul 6)
  convert h using 1
  · funext y; simp only [scg', Pi.add_apply, Pi.sub_apply, id]
  · simp only [scg'']; norm_num; ring

theorem scG_hasDerivAt (z : ℂ) : HasDerivAt scG (scG' z) z := by
  have h := (((hasDerivAt_pow 4 z).const_mul 3).add ((hasDerivAt_pow 3 z).const_mul 2)).sub
    ((hasDerivAt_pow 2 z).const_mul 3)
  convert h using 1
  · funext y; simp only [scG, Pi.add_apply, Pi.sub_apply]
  · simp only [scG']; norm_num; ring

theorem scf_hasFDerivAt (x : Fin 2 → ℝ) : HasFDerivAt scf (scf' x) x := by
  have h0 := (scg_hasDerivAt (x 0)).comp_hasFDerivAt x (scPrj 0).hasFDerivAt
  have h1 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (scPrj 1).hasFDerivAt
  convert h0.add h1 using 1
  · funext y; simp [scf, scPrj]
  · refine ContinuousLinearMap.ext fun h => ?_
    simp [scf', scPrj]

theorem scf'_hasFDerivAt (x : Fin 2 → ℝ) : HasFDerivAt scf' (scf'' x) x := by
  have h0 := ((scg'_hasDerivAt (x 0)).comp_hasFDerivAt x (scPrj 0).hasFDerivAt).smul_const
    (scPrj 0)
  have h1 := (((scPrj 1).hasFDerivAt (x := x)).const_mul (2 : ℝ)).smul_const (scPrj 1)
  convert h0.add h1 using 1
  · funext y; simp [scf', scPrj]
  · refine ContinuousLinearMap.ext fun h => ?_
    simp [scf'', scPrj]

theorem scF_hasFDerivAt (z : Fin 2 → ℂ) : HasFDerivAt scF (scF' z) z := by
  have h0 := (scG_hasDerivAt (z 0)).comp_hasFDerivAt z (scPrjC 0).hasFDerivAt
  have h1 := (hasDerivAt_pow 2 (z 1)).comp_hasFDerivAt z (scPrjC 1).hasFDerivAt
  convert h0.add h1 using 1
  · funext y; simp [scF, scPrjC]
  · refine ContinuousLinearMap.ext fun h => ?_
    simp [scF', scPrjC]

theorem scG'_hasDerivAt (w : ℂ) : HasDerivAt scG' (36 * w ^ 2 + 12 * w - 6) w := by
  have h := (((hasDerivAt_pow 3 w).const_mul 12).add ((hasDerivAt_pow 2 w).const_mul 6)).sub
    ((hasDerivAt_id w).const_mul 6)
  convert h using 1
  · funext u; simp only [scG', Pi.add_apply, Pi.sub_apply, id]
  · norm_num; ring

theorem scF'_hasFDerivAt (z : Fin 2 → ℂ) :
    HasFDerivAt scF' (((36 * z 0 ^ 2 + 12 * z 0 - 6) • scPrjC 0).smulRight (scPrjC 0) +
      ((2 : ℂ) • scPrjC 1).smulRight (scPrjC 1)) z := by
  have h0 := ((scG'_hasDerivAt (z 0)).comp_hasFDerivAt z (scPrjC 0).hasFDerivAt).smul_const
    (scPrjC 0)
  have h1 := (((scPrjC 1).hasFDerivAt (x := z)).const_mul (2 : ℂ)).smul_const (scPrjC 1)
  convert h0.add h1 using 1
  funext y; simp [scF', scPrjC]

theorem scF'_differentiableAt : DifferentiableAt ℂ scF' (fun j => ((0 : Fin 2 → ℝ) j : ℂ)) :=
  (scF'_hasFDerivAt _).differentiableAt

theorem scf_ext (x : Fin 2 → ℝ) : scF (fun j => (x j : ℂ)) = scf x := by
  simp only [scF, scf, scG, scg]; push_cast; ring

/-- Hessian at the well: `diag(18, 2)`. -/
theorem scf''_well (h : Fin 2 → ℝ) :
    scf'' ![-1, 0] h h = h ⬝ᵥ (diagonal ![18, 2] *ᵥ h) := by
  simp [scf'', scPrj, scg'', dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  ring

/-- Hessian at the barrier: `diag(−6, 2)`. -/
theorem scf''_barrier (h : Fin 2 → ℝ) :
    scf'' 0 h h = h ⬝ᵥ (diagonal scκ *ᵥ h) := by
  simp [scf'', scPrj, scg'', scκ, dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  ring

theorem scv_orth (i j : Fin 2) : scv i ⬝ᵥ scv j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [scv, dotProduct, Fin.sum_univ_two]

theorem scv_eig (i : Fin 2) : diagonal scκ *ᵥ scv i = scκ i • scv i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [scv, scκ, mulVec_diagonal]

theorem scκ_ne (i : Fin 2) : scκ i ≠ 0 := by
  fin_cases i <;> norm_num [scκ]

theorem scκ_oneNeg : (Finset.univ.filter fun i => scκ i < 0).card = 1 := by
  have h : (Finset.univ.filter fun i => scκ i < 0) = {0} := by
    ext i
    fin_cases i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] <;>
      norm_num [scκ]
  rw [h, Finset.card_singleton]

/-- Known answer: the rotated contour through the saddle is `z(y) = (−i y₀, y₁)`. -/
theorem sc_contourPoint (y : Fin 2 → ℝ) :
    saddleContourPoint 0 scv scκ y = ![-Complex.I * y 0, y 1] := by
  funext j
  fin_cases j <;>
    norm_num [saddleContourPoint, saddleContourRe, saddleContourIm, scv, scκ, Fin.sum_univ_two]

/-- Known answer: on the contour, `Re F = 3y₀⁴ + 3y₀² + y₁²`. -/
theorem sc_contour_re (y : Fin 2 → ℝ) :
    (scF (saddleContourPoint 0 scv scκ y)).re = 3 * y 0 ^ 4 + 3 * y 0 ^ 2 + y 1 ^ 2 := by
  rw [sc_contourPoint]
  have hz : scF ![-Complex.I * y 0, y 1] =
      ((3 * y 0 ^ 4 + 3 * y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) + ((2 * y 0 ^ 3 : ℝ) : ℂ) * Complex.I := by
    simp only [scF, scG, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination (3 * (y 0 : ℂ) ^ 4 * (Complex.I ^ 2 - 1) - 2 * (y 0 : ℂ) ^ 3 * Complex.I -
      3 * (y 0 : ℂ) ^ 2) * Complex.I_sq
  rw [hz]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- The sup norm on `ℝ²` is controlled by the Euclidean square. -/
theorem sc_norm_sq_le (y : Fin 2 → ℝ) : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  have hLe : ‖y‖ ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  calc ‖y‖ ^ 2 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLe 2
    _ = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)

theorem sc_sepC : ∀ δ > 0, ∃ η > 0, ∀ y : Fin 2 → ℝ, δ ≤ ‖y‖ →
    scf 0 + η ≤ (scF (saddleContourPoint 0 scv scκ y)).re := by
  intro δ hδ
  refine ⟨δ ^ 2, by positivity, fun y hy => ?_⟩
  rw [sc_contour_re]
  have h0 : scf 0 = 0 := by simp [scf, scg]
  have hSq : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ.le hy 2
  have hN := sc_norm_sq_le y
  rw [h0]
  nlinarith [sq_nonneg (y 0 ^ 2), sq_nonneg (y 0)]

/-- Integrability of a product Gaussian on `ℝ²`. -/
theorem sc_gauss_int (a : ℝ) (ha : 0 < a) (c : Fin 2 → ℝ) :
    Integrable (fun y : Fin 2 → ℝ => Real.exp (-a * ((y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2))) := by
  have h := Integrable.fintype_prod (f := fun (i : Fin 2) (t : ℝ) => Real.exp (-a * (t - c i) ^ 2))
    (μ := fun _ => (volume : Measure ℝ))
    (fun i => (integrable_exp_neg_mul_sq ha).comp_sub_right (c i))
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [Fin.prod_univ_two, ← Real.exp_add]
  congr 1
  ring

theorem sc_intC : Integrable (fun y : Fin 2 → ℝ =>
    Real.exp (-((scF (saddleContourPoint 0 scv scκ y)).re - scf 0))) := by
  have h0 : scf 0 = 0 := by simp [scf, scg]
  have hG := sc_gauss_int 1 one_pos 0
  refine hG.mono' ?_ (Eventually.of_forall fun y => ?_)
  · have hC : Continuous fun y : Fin 2 → ℝ =>
        Real.exp (-((3 * y 0 ^ 4 + 3 * y 0 ^ 2 + y 1 ^ 2) - scf 0)) := by fun_prop
    refine hC.aestronglyMeasurable.congr (Eventually.of_forall fun y => ?_)
    simp only [sc_contour_re]
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sc_contour_re, h0]
    apply Real.exp_le_exp.2
    simp only [Pi.zero_apply, sub_zero]
    nlinarith [sq_nonneg (y 0 ^ 2), sq_nonneg (y 0)]

/-- `f(x) − f(−1, 0) ≥ (2/3)((x₀ + 1)² + x₁²)`. -/
theorem sc_lower (x : Fin 2 → ℝ) :
    2 / 3 * ((x 0 + 1) ^ 2 + x 1 ^ 2) ≤ scf x - scf ![-1, 0] := by
  have hFact : scf x - scf ![-1, 0] = (x 0 + 1) ^ 2 * (3 * x 0 ^ 2 - 4 * x 0 + 2) + x 1 ^ 2 := by
    simp only [scf, scg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hFact]
  have hq : 2 / 3 ≤ 3 * x 0 ^ 2 - 4 * x 0 + 2 := by nlinarith [sq_nonneg (x 0 - 2 / 3)]
  nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1)]

theorem sc_sep : ∀ δ > 0, ∃ η > 0, ∀ x : Fin 2 → ℝ, δ ≤ ‖x - ![-1, 0]‖ →
    scf ![-1, 0] + η ≤ scf x := by
  intro δ hδ
  refine ⟨2 / 3 * δ ^ 2, by positivity, fun x hx => ?_⟩
  have hSq : δ ^ 2 ≤ ‖x - ![-1, 0]‖ ^ 2 := pow_le_pow_left₀ hδ.le hx 2
  have hN := sc_norm_sq_le (x - ![-1, 0])
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_neg_eq_add, sub_zero] at hN
  linarith [sc_lower x]

theorem sc_int : Integrable (fun x : Fin 2 → ℝ => Real.exp (-(scf x - scf ![-1, 0]))) := by
  have hG := sc_gauss_int (2 / 3) (by norm_num) ![-1, 0]
  refine hG.mono' (by simp only [scf, scg]; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have := sc_lower x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add,
    sub_zero]
  linarith

/-- **Witness of the `N`-dimensional rate theorem** (`N = 2`): all hypotheses hold together for
the double well with a transverse harmonic mode, and `Γ ~ √3 e^{−2/ħ}`. -/
theorem sc_rate :
    Tendsto (fun ħ => saddleContourImFRate scf scF 0 scv scκ ħ /
      (Real.sqrt ((diagonal ![18, 2]).det / |(diagonal scκ).det|) *
        Real.exp (-(scf 0 - scf ![-1, 0]) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  have hA : (diagonal ![(18 : ℝ), 2]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hCrit : scf' 0 = 0 := by
    refine ContinuousLinearMap.ext fun h => ?_
    simp [scf', scg', scPrj]
  have hF' : DifferentiableAt ℂ scF' (fun j => ((0 : Fin 2 → ℝ) j : ℂ)) := scF'_differentiableAt
  exact saddleContourImFRate_asymptotic scf scf' (scf'' ![-1, 0]) ![-1, 0] (diagonal ![18, 2])
    scf_hasFDerivAt (scf'_hasFDerivAt _) scf''_well hA sc_sep sc_int (scf'' 0) 0
    (diagonal scκ) scv scκ scF scF' (scf'_hasFDerivAt 0) hCrit scf''_barrier scv_orth scv_eig
    scκ_ne scκ_oneNeg scf_ext scF_hasFDerivAt hF' sc_sepC sc_intC

/-- Known answer: the prefactor is `√3` and the barrier height is `2`. -/
example (ħ : ℝ) :
    Real.sqrt ((diagonal ![(18 : ℝ), 2]).det / |(diagonal scκ).det|) *
      Real.exp (-(scf 0 - scf ![-1, 0]) / ħ) = Real.sqrt 3 * Real.exp (-2 / ħ) := by
  simp only [det_diagonal, Fin.prod_univ_two, scκ, scf, scg, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply]
  norm_num

end Coelestis.RateTheory.Test
