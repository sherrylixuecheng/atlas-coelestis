import Mathlib

/-!
# Region transfer, Bloch vectors and gap opening for the rectangular lattice (CD-03)

Theory: the Kronig-Penney dispersion of CD-03 compares a transfer-matrix discriminant with the
cosine of the Bloch phase; the wave equation and the Bloch vector are not part of that entry.
Setting: real wave numbers in the well and the barrier (energy above the barrier).
Proved: a solution of `y'' = -q² y` is propagated by the region transfer matrix; a real two by
two matrix of determinant one and trace `2 cos θ` has a Bloch vector; at total phase `n π` the
discriminant has modulus above one unless `sin (q_w w) = 0`.
Proof sketch: two constants of motion; the characteristic equation; the addition formula.
Not covered: completeness of the band spectrum, energies below the barrier.
Catalogue id: CD-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix

/-- Kronig-Penney discriminant in terms of the two wave numbers and widths. -/
noncomputable def kpDiscriminant (qb qw b w : ℝ) : ℝ :=
  Real.cos (qb * b) * Real.cos (qw * w) -
    (qb / qw + qw / qb) / 2 * Real.sin (qb * b) * Real.sin (qw * w)

/-- A solution of the constant-potential wave equation is carried across a region of width `x`
by the region transfer matrix. -/
theorem region_transfer_of_wave_equation {q : ℝ} (hq : q ≠ 0) {y y' : ℝ → ℝ}
    (hFirst : ∀ x, HasDerivAt y (y' x) x) (hSecond : ∀ x, HasDerivAt y' (-(q ^ 2) * y x) x)
    (x : ℝ) :
    y x = Real.cos (q * x) * y 0 + Real.sin (q * x) / q * y' 0 ∧
      y' x = -(q * Real.sin (q * x)) * y 0 + Real.cos (q * x) * y' 0 := by
  let A : ℝ → ℝ := fun x => q * y x * Real.cos (q * x) - y' x * Real.sin (q * x)
  let B : ℝ → ℝ := fun x => q * y x * Real.sin (q * x) + y' x * Real.cos (q * x)
  have hInner (x : ℝ) : HasDerivAt (fun x => q * x) q x := by
    simpa using (hasDerivAt_id' x).const_mul q
  have hA (x : ℝ) : HasDerivAt A 0 x := by
    refine ((((hFirst x).const_mul q).mul (hInner x).cos).sub
      ((hSecond x).mul (hInner x).sin)).congr_deriv ?_
    ring
  have hB (x : ℝ) : HasDerivAt B 0 x := by
    refine ((((hFirst x).const_mul q).mul (hInner x).sin).add
      ((hSecond x).mul (hInner x).cos)).congr_deriv ?_
    ring
  have hAconst : A x = A 0 := is_const_of_deriv_eq_zero
    (fun x => (hA x).differentiableAt) (fun x => (hA x).deriv) x 0
  have hBconst : B x = B 0 := is_const_of_deriv_eq_zero
    (fun x => (hB x).differentiableAt) (fun x => (hB x).deriv) x 0
  simp only [A, B, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add]
    at hAconst hBconst
  have hUnit := Real.sin_sq_add_cos_sq (q * x)
  constructor
  · have hScaled : q * y x = q * (Real.cos (q * x) * y 0 + Real.sin (q * x) / q * y' 0) := by
      have hCancel : q * (Real.sin (q * x) / q * y' 0) = Real.sin (q * x) * y' 0 := by
        field_simp
      rw [mul_add, hCancel]
      linear_combination Real.cos (q * x) * hAconst + Real.sin (q * x) * hBconst -
        q * y x * hUnit
    exact mul_left_cancel₀ hq hScaled
  · linear_combination Real.cos (q * x) * hBconst - Real.sin (q * x) * hAconst - y' x * hUnit

/-- A real cell matrix with determinant one and trace `2 cos θ` has a nonzero vector that is
multiplied by the Bloch phase. -/
theorem exists_bloch_vector (M : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) (hDet : M.det = 1)
    (hTrace : M.trace = 2 * Real.cos θ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      M.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = Complex.exp (θ * Complex.I) • v := by
  let c : ℂ := Complex.exp (θ * Complex.I)
  have hQuadratic : c ^ 2 - 2 * (Real.cos θ : ℂ) * c + 1 = 0 := by
    have hc : c = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I θ
    have hUnit : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    rw [hc]
    linear_combination (Real.sin θ : ℂ) ^ 2 * Complex.I_sq - hUnit
  have hDet' : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hDet
    exact_mod_cast hDet
  have hTrace' : (M 0 0 : ℂ) + M 1 1 = 2 * (Real.cos θ : ℂ) := by
    rw [Matrix.trace_fin_two] at hTrace
    exact_mod_cast hTrace
  have hSingular : (M.map (Complex.ofReal : ℝ → ℂ) - c • 1).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
    linear_combination hQuadratic + hDet' - c * hTrace'
  obtain ⟨v, hv, hKernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hSingular
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hKernel
  exact hKernel

/-- Discriminant at total phase `n π`. -/
theorem kpDiscriminant_at_resonance {qb qw b w : ℝ} (n : ℕ)
    (hPhase : qb * b + qw * w = n * Real.pi) :
    kpDiscriminant qb qw b w =
      (-1) ^ n * (1 + ((qb / qw + qw / qb) / 2 - 1) * Real.sin (qw * w) ^ 2) := by
  have hBarrier : qb * b = n * Real.pi - qw * w := by linarith
  have hSquare := Real.sin_sq_add_cos_sq (qw * w)
  unfold kpDiscriminant
  rw [hBarrier, Real.cos_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub]
  linear_combination (-1) ^ n * hSquare

/-- For unequal wave numbers every energy with total phase `n π` lies in a gap, unless the well
phase is a multiple of `π`. -/
theorem kp_gap_open_at_resonance {qb qw b w : ℝ} (hqb : 0 < qb) (hqw : 0 < qw) (hne : qb ≠ qw)
    (n : ℕ) (hPhase : qb * b + qw * w = n * Real.pi) (hWell : Real.sin (qw * w) ≠ 0) :
    1 < |kpDiscriminant qb qw b w| := by
  have hRatio : 0 < (qb / qw + qw / qb) / 2 - 1 := by
    have hForm : (qb / qw + qw / qb) / 2 - 1 = (qb - qw) ^ 2 / (2 * (qb * qw)) := by
      field_simp
      ring
    rw [hForm]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have hExcess := mul_pos hRatio (sq_pos_of_ne_zero hWell)
  rw [kpDiscriminant_at_resonance n hPhase, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by linarith)]
  linarith

/-- Not every resonance opens a gap: with `q_w w = π` and `q_b b = 2π` the discriminant is a
band edge from both sides, `|D| = 1`, although the wave numbers differ. -/
theorem kp_closed_gap_counterexample :
    |kpDiscriminant (2 * Real.pi) Real.pi 1 1| = 1 := by
  rw [kpDiscriminant, mul_one, mul_one, Real.sin_two_pi, Real.cos_two_pi, Real.cos_pi]
  norm_num

end Coelestis.CondensedMatter
