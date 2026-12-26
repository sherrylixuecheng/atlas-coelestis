import Mathlib

/-!
# QF-158 · Ward identity on a finite lattice from a pure-gauge background

Setting. `ι` is a finite set of lattice sites (with any internal labels), `σ` a finite
set of configurations of the other fields with complex weights `w`, and `D s` the
fermion kernel (hopping matrix) in configuration `s`. A real background link field
`A` enters by Peierls coupling, `D_ij ↦ exp(i A_ij) D_ij` (`wardPeierls`). The full
propagator in the background includes the fermion determinant,
`S[A] = (Σ_s w_s det D_s[A])⁻¹ Σ_s w_s det D_s[A] · D_s[A]⁻¹` (`wardFullPropagator`).
For a pure-gauge background `A_ij = t (α_i − α_j)` with gauge function `α`, every
kernel is conjugated by the diagonal phase `g_t = diag(exp(i t α))`, so the determinant
is unchanged and the full propagator is conjugated as well.

Results.
* `ward_full_vertex_of_gauge_background`: the vertex, i.e. the response of the full
  inverse propagator to the longitudinal background at `t = 0`, is fixed by the inverse
  propagator itself: `d/dt (S[t(α_i − α_j)]⁻¹)_ij |₀ = i (α_i − α_j) (S⁻¹)_ij`.
  This is the general-gauge-function Ward–Takahashi identity on a finite lattice.
* `ward_position_commutator`: with `α = x` a position coordinate the vertex is the
  commutator `i [x, S⁻¹]`, the position-space form of Ward's `∂_p S⁻¹`.

No Ward–Takahashi identity is assumed: the only input is the Peierls coupling.
Matrix inverses are Mathlib's `Matrix.inv`, which is zero for singular matrices; if the
partition sum vanishes or `S` is singular, both sides are zero and the statement holds
vacuously, so the test checks an invertible example with a nonzero derivative.

Not covered: dynamical photons and gauge fixing, the vertex as a one-particle-irreducible
three-point function, the identification `i[x, S⁻¹] = ∂_p S⁻¹` (true only for
translation-invariant systems), continuum and infinite-volume limits, renormalization
and QED proper (owed by QF-33).

Catalogue id: QF-158 (proposed new propositions; the general-α theorem may instead go to
QF-33). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Peierls coupling of a kernel `D` to a real background link field `A`. -/
noncomputable def wardPeierls {ι : Type*} (D : Matrix ι ι ℂ) (A : ι → ι → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => Complex.exp (Complex.I * (A i j : ℂ)) * D i j

/-- Full propagator in a background link field `A`, fermion determinant included. -/
noncomputable def wardFullPropagator {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (w : σ → ℂ) (D : σ → Matrix ι ι ℂ) (A : ι → ι → ℝ) : Matrix ι ι ℂ :=
  (∑ s, w s * (wardPeierls (D s) A).det)⁻¹ •
    ∑ s, (w s * (wardPeierls (D s) A).det) • (wardPeierls (D s) A)⁻¹

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem conj_det {P Q : Matrix ι ι ℂ} (hPQ : P * Q = 1) (M : Matrix ι ι ℂ) :
    (P * M * Q).det = M.det := by
  have hUnit : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  linear_combination M.det * hUnit

private theorem conj_inv {P Q : Matrix ι ι ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (M : Matrix ι ι ℂ) : (P * M * Q)⁻¹ = P * M⁻¹ * Q := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hPQ,
    Matrix.inv_eq_left_inv hQP, Matrix.mul_assoc]

private theorem phase_mul (α : ι → ℝ) (t : ℝ) :
    Matrix.diagonal (fun k => Complex.exp (Complex.I * (α k : ℂ) * t)) *
      Matrix.diagonal (fun k => Complex.exp (-(Complex.I * (α k : ℂ)) * t)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]

private theorem phase_mul' (α : ι → ℝ) (t : ℝ) :
    Matrix.diagonal (fun k => Complex.exp (-(Complex.I * (α k : ℂ)) * t)) *
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (α k : ℂ) * t)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero]

private theorem peierls_conj (α : ι → ℝ) (t : ℝ) (D : Matrix ι ι ℂ) :
    wardPeierls D (fun k l => t * (α k - α l)) =
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (α k : ℂ) * t)) * D *
        Matrix.diagonal (fun k => Complex.exp (-(Complex.I * (α k : ℂ)) * t)) := by
  ext k l
  simp only [wardPeierls, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hPhase : Complex.exp (Complex.I * ((t * (α k - α l) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α k : ℂ) * t) *
        Complex.exp (-(Complex.I * (α l : ℂ)) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hPhase]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem peierls_zero (D : Matrix ι ι ℂ) : wardPeierls D (fun _ _ => 0) = D := by
  ext k l
  simp [wardPeierls]

private theorem full_conj {σ : Type*} [Fintype σ] (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (α : ι → ℝ) (t : ℝ) :
    wardFullPropagator w D (fun k l => t * (α k - α l)) =
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (α k : ℂ) * t)) *
        wardFullPropagator w D (fun _ _ => 0) *
        Matrix.diagonal (fun k => Complex.exp (-(Complex.I * (α k : ℂ)) * t)) := by
  have hPQ := phase_mul α t
  have hQP := phase_mul' α t
  simp only [wardFullPropagator, peierls_conj α t, peierls_zero, conj_det hPQ,
    conj_inv hPQ hQP, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]

private theorem phase_hasDerivAt (z : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * t)) z 0 := by
  have h := (((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul z).cexp).comp_ofReal
  exact h.congr_deriv (by simp)

end Helpers

/-- The vertex (response of the full inverse propagator to a longitudinal background)
is fixed by the inverse propagator: `i (α_i − α_j) (S⁻¹)_ij`. -/
theorem ward_full_vertex_of_gauge_background {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (w : σ → ℂ) (D : σ → Matrix ι ι ℂ) (α : ι → ℝ) (i j : ι) :
    HasDerivAt
      (fun t : ℝ => (wardFullPropagator w D (fun k l => t * (α k - α l)))⁻¹ i j)
      (Complex.I * ((α i : ℂ) - (α j : ℂ)) * (wardFullPropagator w D (fun _ _ => 0))⁻¹ i j)
      0 := by
  have hInv : ∀ t : ℝ, (wardFullPropagator w D (fun k l => t * (α k - α l)))⁻¹ =
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (α k : ℂ) * t)) *
        (wardFullPropagator w D (fun _ _ => 0))⁻¹ *
        Matrix.diagonal (fun k => Complex.exp (-(Complex.I * (α k : ℂ)) * t)) := by
    intro t
    rw [full_conj w D α t, conj_inv (phase_mul α t) (phase_mul' α t)]
  have hEntry : (fun t : ℝ => (wardFullPropagator w D (fun k l => t * (α k - α l)))⁻¹ i j) =
      fun t : ℝ => Complex.exp (Complex.I * (α i : ℂ) * t) *
        (wardFullPropagator w D (fun _ _ => 0))⁻¹ i j *
        Complex.exp (-(Complex.I * (α j : ℂ)) * t) := by
    funext t
    rw [hInv t, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hEntry]
  have hVertex := ((phase_hasDerivAt (Complex.I * (α i : ℂ))).mul_const
    ((wardFullPropagator w D (fun _ _ => 0))⁻¹ i j)).mul
    (phase_hasDerivAt (-(Complex.I * (α j : ℂ))))
  refine hVertex.congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
  ring

/-- With the gauge function a position coordinate `x`, the vertex is `i [x, S⁻¹]`. -/
theorem ward_position_commutator {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (w : σ → ℂ) (D : σ → Matrix ι ι ℂ) (x : ι → ℝ) (i j : ι) :
    HasDerivAt
      (fun t : ℝ => (wardFullPropagator w D (fun k l => t * (x k - x l)))⁻¹ i j)
      (Complex.I * (Matrix.diagonal (fun k => (x k : ℂ)) *
          (wardFullPropagator w D (fun _ _ => 0))⁻¹ -
        (wardFullPropagator w D (fun _ _ => 0))⁻¹ * Matrix.diagonal (fun k => (x k : ℂ))) i j)
      0 := by
  convert ward_full_vertex_of_gauge_background w D x i j using 1
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end Coelestis.QuantumFieldTheory
