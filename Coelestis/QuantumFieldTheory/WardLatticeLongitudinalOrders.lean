import Coelestis.QuantumFieldTheory.WardLatticeMixedLongitudinal
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# QF-33 · Arbitrary longitudinal order on a finite Peierls lattice

Fix a real background link field and one site-diagonal gauge direction.
The first Ward identity at every translated background supplies a scalar
ODE for each entry of the inverse propagator along that path. Iterating
the derivative multiplies by the same endpoint difference at each order.
In matrix form this is the repeated commutator with the diagonal direction
and a power of the imaginary unit. The result reuses the finite weighted
Peierls model and its total matrix inverse. Its inverse-propagator
interpretation requires a nonzero partition function and an invertible
propagator. Transverse responses, non-Abelian gauge identities and
continuum limits remain outside the statement.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Commutation with the diagonal generator of a site gauge direction. -/
def wardSiteDiagonalCommutator (α : ι → ℝ) (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (α i : ℂ)) * S - S * Matrix.diagonal (fun i => (α i : ℂ))

/-- Each longitudinal derivative multiplies the inverse-propagator entry
by the same endpoint phase gradient. -/
theorem ward_full_longitudinal_iterated_entry (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n
      (fun s : ℝ => (wardFullPropagator w D (fun k l => B k l + s * (α k - α l)))⁻¹ i j) t =
      (Complex.I * ((α i : ℂ) - (α j : ℂ))) ^ n *
        (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹ i j := by
  let F (s : ℝ) := (wardFullPropagator w D (fun k l => B k l + s * (α k - α l)))⁻¹ i j
  let γ : ℂ := Complex.I * ((α i : ℂ) - (α j : ℂ))
  have hDeriv (s : ℝ) : HasDerivAt F (γ * F s) s := by
    let Bs (k l : ι) := B k l + s * (α k - α l)
    have hLocal := ward_full_vertex_at_background w D Bs α i j
    have hs : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id' s).sub_const s
    have h := hLocal.scomp_of_eq s hs (by simp)
    have hPath :
        (fun r : ℝ => (wardFullPropagator w D
          (fun k l => Bs k l + (r - s) * (α k - α l)))⁻¹ i j) = F := by
      funext r
      have hField : (fun k l => Bs k l + (r - s) * (α k - α l)) =
          (fun k l => B k l + r * (α k - α l)) := by
        funext k l
        dsimp only [Bs]
        ring
      exact congrArg (fun A => (wardFullPropagator w D A)⁻¹ i j) hField
    change HasDerivAt (fun r : ℝ => (wardFullPropagator w D
      (fun k l => Bs k l + (r - s) * (α k - α l)))⁻¹ i j) ((1 : ℝ) • (γ * F s)) s at h
    rwa [hPath, one_smul] at h
  have hOrder (m : ℕ) : iteratedDeriv m F = fun s => γ ^ m * F s := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      rw [((hDeriv s).const_mul (γ ^ m)).deriv, pow_succ]
      exact (mul_assoc (γ ^ m) γ (F s)).symm
  exact congrFun (hOrder n) t

private theorem ward_diagonal_commutator_iterate_entry (α : ι → ℝ) (S : Matrix ι ι ℂ)
    (i j : ι) (n : ℕ) :
    ((wardSiteDiagonalCommutator α)^[n] S) i j =
      ((α i : ℂ) - (α j : ℂ)) ^ n * S i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', wardSiteDiagonalCommutator, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, ih, pow_succ]
    ring

/-- In matrix language the nth response is the nth diagonal commutator,
with one factor of the imaginary unit per longitudinal insertion. -/
theorem ward_full_longitudinal_iterated_commutator (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n
      (fun s : ℝ => (wardFullPropagator w D (fun k l => B k l + s * (α k - α l)))⁻¹ i j) t =
      Complex.I ^ n * (((wardSiteDiagonalCommutator α)^[n])
        (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹) i j := by
  rw [ward_full_longitudinal_iterated_entry, ward_diagonal_commutator_iterate_entry, mul_pow,
    mul_assoc]

end Coelestis.QuantumFieldTheory
