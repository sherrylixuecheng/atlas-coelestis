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
Catalogue id: CD-12. Draft author: Claude Opus 5.6. Unbuilt.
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
  by_cases hEqual : e i = e j
  · have hSame : bandOccupation O i = bandOccupation O j := by
      unfold bandOccupation
      by_cases hi : i ∈ O <;> by_cases hj : j ∈ O
      · rw [if_pos hi, if_pos hj]
      · exact absurd hEqual (hGap i hi j hj)
      · exact absurd hEqual.symm (hGap j hj i hi)
      · rw [if_neg hi, if_neg hj]
    simp [hEqual, hSame]
  · have hDiff : ((e i - e j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hEqual)
    unfold projectorDerivative
    rw [Complex.ofReal_div]
    field_simp

/-- The response solves the first-order equation `[H, ρ₁] = -i E ∂P` in the eigenbasis. -/
theorem fieldResponse_commutator (e : ι → ℝ) (O : Finset ι) (X : Matrix ι ι ℂ) (E : ℝ) :
    diagonal (fun i => (e i : ℂ)) * fieldResponse e O X E -
        fieldResponse e O X E * diagonal (fun i => (e i : ℂ)) =
      (-(Complex.I * E)) • projectorDerivative e O X := by
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hEqual : e i = e j
  · simp [fieldResponse, projectorDerivative, hEqual]
  · have hDiff : ((e i - e j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hEqual)
    have hCancel : ((e i - e j : ℝ) : ℂ) * fieldResponse e O X E i j =
        -(Complex.I * E) * projectorDerivative e O X i j := by
      unfold fieldResponse
      field_simp
    rw [Complex.ofReal_sub] at hCancel
    linear_combination hCancel

/-- The current of the first-order response is minus the field times the curvature summed over
all filled bands. -/
theorem filled_band_current_eq_curvature (e : ι → ℝ) (O : Finset ι) (X Y : Matrix ι ι ℂ)
    (E : ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (Y * fieldResponse e O X E).trace =
      ((-(E * ∑ n ∈ O, interbandCurvature e X Y n) : ℝ) : ℂ) := by
  let a : ι → ι → ℂ := fun i j => X i j * Y j i / (((e i - e j) ^ 2 : ℝ) : ℂ)
  have hExchange (i j : ι) : a j i = conj (a i j) := by
    have hXij : conj (X i j) = X j i := hX.apply j i
    have hYji : conj (Y j i) = Y i j := hY.apply i j
    simp only [a, map_div₀, map_mul, Complex.conj_ofReal, hXij, hYji]
    rw [show (e j - e i) ^ 2 = (e i - e j) ^ 2 by ring]
  have hEntry (i j : ι) : Y j i * fieldResponse e O X E i j =
      -(Complex.I * E) *
        ((bandOccupation O i : ℂ) * a i j - (bandOccupation O j : ℂ) * a i j) := by
    simp only [fieldResponse, projectorDerivative, a]
    push_cast
    ring
  have hTrace : (Y * fieldResponse e O X E).trace =
      ∑ i, ∑ j, Y j i * fieldResponse e O X E i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  have hSwap : ∑ i, ∑ j, (bandOccupation O j : ℂ) * a i j =
      ∑ i, ∑ j, (bandOccupation O i : ℂ) * conj (a i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hExchange i j]
  have hImag (i j : ι) : a i j - conj (a i j) =
      ((2 * ((X i j * Y j i).im / (e i - e j) ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    simp only [a, Complex.div_ofReal_im]
  have hBand (i : ι) : ∑ j, (a i j - conj (a i j)) =
      -((interbandCurvature e X Y i : ℝ) : ℂ) * Complex.I := by
    rw [Finset.sum_congr rfl fun j _ => hImag i j, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← Finset.mul_sum]
    unfold interbandCurvature
    push_cast
    ring
  have hCollect : ∑ i, ∑ j, ((bandOccupation O i : ℂ) * a i j - (bandOccupation O j : ℂ) * a i j) =
      -((∑ n ∈ O, interbandCurvature e X Y n : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_sub_distrib]
    rw [hSwap]
    simp only [← Finset.sum_sub_distrib, ← mul_sub, ← Finset.mul_sum, hBand]
    have hOccupied (i : ι) : (bandOccupation O i : ℂ) *
        (-((interbandCurvature e X Y i : ℝ) : ℂ) * Complex.I) =
        if i ∈ O then -((interbandCurvature e X Y i : ℝ) : ℂ) * Complex.I else 0 := by
      unfold bandOccupation
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => hOccupied i, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, Finset.sum_neg_distrib,
      Complex.ofReal_sum]
  rw [hTrace, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hEntry i j]
  simp only [← Finset.mul_sum]
  rw [hCollect]
  push_cast
  linear_combination ((E : ℂ) * ∑ n ∈ O, (interbandCurvature e X Y n : ℂ)) * Complex.I_mul_I

/-- Without a gap the first-order equation can have no solution: two degenerate bands, one
filled, coupled by the driving matrix. -/
theorem gapless_response_counterexample :
    ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
      diagonal (fun _ => (0 : ℂ)) * R - R * diagonal (fun _ => (0 : ℂ)) = !![0, 1; 1, 0] := by
  rintro ⟨R, hR⟩
  have hEntry := congrFun (congrFun hR 0) 1
  simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry

end Coelestis.CondensedMatter
