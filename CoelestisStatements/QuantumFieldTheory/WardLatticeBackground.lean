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

/-- The vertex (response of the full inverse propagator to a longitudinal background)
is fixed by the inverse propagator: `i (α_i − α_j) (S⁻¹)_ij`. -/
theorem ward_full_vertex_of_gauge_background {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (w : σ → ℂ) (D : σ → Matrix ι ι ℂ) (α : ι → ℝ) (i j : ι) :
    HasDerivAt
      (fun t : ℝ => (wardFullPropagator w D (fun k l => t * (α k - α l)))⁻¹ i j)
      (Complex.I * ((α i : ℂ) - (α j : ℂ)) * (wardFullPropagator w D (fun _ _ => 0))⁻¹ i j)
      0 := by
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
