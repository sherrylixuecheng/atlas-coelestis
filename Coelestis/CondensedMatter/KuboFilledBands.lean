import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Static current response of filled bands equals the Berry-curvature sum (CD-12)

Theory: at one crystal momentum, a constant field drives the first-order density-matrix
correction `ρ₁` of the projector onto the filled bands; the current is the trace with the
velocity matrix.
Setting: a finite band space in the energy eigenbasis with energies `e`, filled set `O`, and
Hermitian momentum derivatives `X`, `Y` of the Hamiltonian; energies of filled and empty bands
differ.
Proved: `ρ₁` solves the first-order equation `[H, ρ₁] = -i E ∂P`, and its current is minus the
field times the sum of the filled-band curvatures. Degeneracies inside the filled set are
allowed, with the convention that a term with zero denominator is zero.
Proof sketch: the interband summand is conjugated by exchanging its two indices.
Not covered: the zone integral, its integrality, scattering, and the thermodynamic limit.
Catalogue id: CD-12. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Occupation number of a band. -/
def bandOccupation (O : Finset ι) (i : ι) : ℝ := if i ∈ O then 1 else 0

/-- Momentum derivative of the filled-band projector, in the energy eigenbasis. -/
noncomputable def projectorDerivative (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  fun i j => X i j * ((bandOccupation O i - bandOccupation O j) / (e i - e j) : ℝ)

/-- First-order density-matrix correction in a constant field `E`. -/
noncomputable def fieldResponse (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) (E : ℝ) :
    Matrix ι ι ℂ :=
  fun i j => -(Complex.I * E) * projectorDerivative e O X i j / ((e i - e j : ℝ) : ℂ)

/-- Berry curvature of band `n` as an interband sum. -/
noncomputable def interbandCurvature (e : ι → ℝ) (X Y : Matrix ι ι ℂ) (n : ι) : ℝ :=
  -2 * ∑ m, (X n m * Y m n).im / (e n - e m) ^ 2

/-- The projector derivative solves the differentiated commutation relation `[H, P] = 0`. -/
theorem projectorDerivative_commutator (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ)
    (hGap : ∀ i ∈ O, ∀ j ∉ O, e i ≠ e j) (i j : ι) :
    ((e i - e j : ℝ) : ℂ) * projectorDerivative e O X i j =
      X i j * ((bandOccupation O i - bandOccupation O j : ℝ) : ℂ) := by
  by_cases hEq : e i = e j
  · have hOcc : bandOccupation O i = bandOccupation O j := by
      by_cases hi : i ∈ O <;> by_cases hj : j ∈ O
      · simp [bandOccupation, hi, hj]
      · exact (hGap i hi j hj hEq).elim
      · exact (hGap j hj i hi hEq.symm).elim
      · simp [bandOccupation, hi, hj]
    simp [projectorDerivative, hOcc]
  · unfold projectorDerivative
    push_cast
    have hSub : (e i : ℂ) - (e j : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hEq)
    field_simp [hSub] <;> ring

/-- The response solves the first-order equation `[H, ρ₁] = -i E ∂P` in the eigenbasis. -/
theorem fieldResponse_commutator (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) (E : ℝ) :
    diagonal (fun i => (e i : ℂ)) * fieldResponse e O X E -
        fieldResponse e O X E * diagonal (fun i => (e i : ℂ)) =
      (-(Complex.I * E)) • projectorDerivative e O X := by
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hEq : e i = e j
  · simp [fieldResponse, projectorDerivative, hEq]
  · unfold fieldResponse
    push_cast
    have hSub : (e i : ℂ) - (e j : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hEq)
    field_simp [hSub] <;> ring

/-- The current of the first-order response is minus the field times the curvature summed over
all filled bands. -/
theorem filled_band_current_eq_curvature (e : ι → ℝ) (O : Finset ι) (X Y : Matrix ι ι ℂ)
    (E : ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (Y * fieldResponse e O X E).trace =
      ((-(E * ∑ n ∈ O, interbandCurvature e X Y n) : ℝ) : ℂ) := by
  let w (i j : ι) : ℂ := X i j * Y j i / (((e i - e j) ^ 2 : ℝ) : ℂ)
  have hConj (i j : ι) : star (w i j) = w j i := by
    have hSq : (e i - e j) ^ 2 = (e j - e i) ^ 2 := by ring
    change (starRingEnd ℂ) (X i j * Y j i / (((e i - e j) ^ 2 : ℝ) : ℂ)) = _
    rw [map_div₀, map_mul]
    have hx : (starRingEnd ℂ) (X i j) = X j i := hX.apply j i
    have hy : (starRingEnd ℂ) (Y j i) = Y i j := hY.apply i j
    rw [hx, hy, Complex.conj_ofReal, hSq] <;> rfl
  have hScalar (i j : ι) :
      -(Complex.I * (E : ℂ)) * (w i j - w j i) =
        (((2 * E) * (X i j * Y j i).im / (e i - e j) ^ 2 : ℝ) : ℂ) := by
    have hIm : (w i j).im = (X i j * Y j i).im / (e i - e j) ^ 2 := by
      exact Complex.div_ofReal_im _ _
    rw [← hConj i j]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hIm]
      ring
    · simp only [Complex.neg_im, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  have hEntry (i j : ι) :
      Y j i * fieldResponse e O X E i j =
        -(Complex.I * (E : ℂ)) * (bandOccupation O i - bandOccupation O j : ℝ) * w i j := by
    unfold fieldResponse projectorDerivative w
    push_cast
    simp only [pow_two, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hTrace : (Y * fieldResponse e O X E).trace =
      -(Complex.I * (E : ℂ)) *
        (∑ i, ∑ j, ((bandOccupation O i - bandOccupation O j : ℝ) : ℂ) * w i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [hEntry, Finset.mul_sum, ← mul_assoc]
  have hRearrange :
      (∑ i, ∑ j, ((bandOccupation O i - bandOccupation O j : ℝ) : ℂ) * w i j) =
      ∑ i, ∑ j, ((bandOccupation O i : ℝ) : ℂ) * (w i j - w j i) := by
    simp only [Complex.ofReal_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hTrace, hRearrange]
  simp only [Finset.mul_sum]
  simp_rw [mul_left_comm (-(Complex.I * (E : ℂ))), hScalar]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj]
  unfold bandOccupation
  have hCollapse (i : ι) :
      (∑ j, (if i ∈ O then (1 : ℝ) else 0) * (2 * E * (X i j * Y j i).im / (e i - e j) ^ 2)) =
        if i ∈ O then ∑ j, 2 * E * (X i j * Y j i).im / (e i - e j) ^ 2 else 0 := by
    by_cases hi : i ∈ O <;> simp [hi]
  simp only [hCollapse, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold interbandCurvature
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Without a gap the first-order equation can have no solution: two degenerate bands, one
filled, coupled by the driving matrix. -/
theorem gapless_response_counterexample :
    ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
      diagonal (fun _ => (0 : ℂ)) * R - R * diagonal (fun _ => (0 : ℂ)) = !![0, 1; 1, 0] := by
  rintro ⟨R, h⟩
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [Matrix.diagonal_zero] at h01

end Coelestis.CondensedMatter
